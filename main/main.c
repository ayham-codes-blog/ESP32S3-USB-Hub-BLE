#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "esp_log.h"
#include "esp_system.h"
#include "esp_ota_ops.h"
#include "esp_partition.h"
#include "esp_mac.h"
#include "nvs_flash.h"
#include "driver/gpio.h"
#include "driver/spi_master.h"
#include "driver/ledc.h"
#include "rom/ets_sys.h"

#include "usb/usb_host.h"
#include "usb/hid_host.h"
#include "usb/hid_usage_keyboard.h"
#include "usb/hid_usage_mouse.h"

#include "nimble/nimble_port.h"
#include "nimble/nimble_port_freertos.h"
#include "host/ble_hs.h"
#include "host/util/util.h"
#include "services/gap/ble_svc_gap.h"
#include "services/gatt/ble_svc_gatt.h"
void ble_store_config_init(void);
#include "store/config/ble_store_config.h"


// ILI9341 Pins (CS-less, SPI_MODE 0, Landscape Rotation 3)
#define LCD_PIN_MOSI 12
#define LCD_PIN_SCLK 48
#define LCD_PIN_DC   47
#define LCD_PIN_RST  3
#define LCD_PIN_BL   39

// Shared PS1 + Sega Controller Pins
#define PIN_PSX_DAT  15
#define PIN_PSX_CMD  16
#define PIN_PSX_ATT  17
#define PIN_PSX_CLK  18
#define PIN_SEGA_BA  7
#define PIN_SEGA_SEL 5
#define PIN_SEGA_CS  6

#define BTN_SELECT   (1UL << 0)
#define BTN_L3       (1UL << 1)
#define BTN_R3       (1UL << 2)
#define BTN_START    (1UL << 3)
#define BTN_UP       (1UL << 4)
#define BTN_RIGHT    (1UL << 5)
#define BTN_DOWN     (1UL << 6)
#define BTN_LEFT     (1UL << 7)
#define BTN_L2       (1UL << 8)
#define BTN_R2       (1UL << 9)
#define BTN_L1       (1UL << 10)
#define BTN_R1       (1UL << 11)
#define BTN_TRIANGLE (1UL << 12)
#define BTN_CIRCLE   (1UL << 13)
#define BTN_CROSS    (1UL << 14)
#define BTN_SQUARE   (1UL << 15)
#define BTN_RS_UP    (1UL << 16)
#define BTN_RS_DOWN  (1UL << 17)
#define BTN_RS_LEFT  (1UL << 18)
#define BTN_RS_RIGHT (1UL << 19)

static spi_device_handle_t lcd_spi;
static uint8_t psxData[9];
static uint16_t btnCurr = 0, btnPrev = 0;
static uint32_t btnCurr32 = 0, padSentMask32 = 0;
static int padType = 0, lastPadType = -1;

static volatile bool usbActive = false;
static bool lastUsbActive = false;
static volatile bool bleConnected = false;
static bool lastBleConn = false;
static uint16_t bleConnHandle = BLE_HS_CONN_HANDLE_NONE;
#include "nvs.h"

static uint16_t kbInputHandle = 0;
static uint16_t mouseInputHandle = 0;
static uint16_t consumerInputHandle = 0;
static bool kbNotifyEnabled = false;
static bool mouseNotifyEnabled = false;
static bool consumerNotifyEnabled = false;

static bool screenSleeping = false;
static bool manualWake = false;
static uint32_t wakeTimerMs = 0;
static volatile bool screenToggleRequested = false;
static volatile bool menuReturnRequested = false;

static uint8_t usbMod = 0;
static uint8_t usbKeys[6] = {0};
static uint8_t padMod = 0;
static uint8_t padKeys[6] = {0};
static uint8_t lastSentKbReport[8] = {0};
static uint8_t prevKeys[6] = {0};
static uint8_t prevMouseButtons = 0;

static hid_host_device_handle_t kb_dev_handle = NULL;
static uint8_t kbLedState = 0;
static volatile bool ledUpdatePending = false;

static void save_hub_bond_to_nvs(void) {
    struct ble_store_value_sec peer_sec;
    struct ble_store_key_sec key_sec = {0};
    if (ble_store_read_peer_sec(&key_sec, &peer_sec) == 0) {
        nvs_handle_t h;
        if (nvs_open("hub_ble_ns", NVS_READWRITE, &h) == ESP_OK) {
            nvs_set_blob(h, "peer_sec", &peer_sec, sizeof(peer_sec));
            nvs_commit(h);
            nvs_close(h);
        }
    }
}

static void restore_hub_bond_from_nvs(void) {
    nvs_handle_t h;
    if (nvs_open("hub_ble_ns", NVS_READONLY, &h) == ESP_OK) {
        struct ble_store_value_sec peer_sec;
        size_t sz = sizeof(peer_sec);
        if (nvs_get_blob(h, "peer_sec", &peer_sec, &sz) == ESP_OK && sz == sizeof(peer_sec)) {
            ble_store_write_peer_sec(&peer_sec);
        }
        nvs_close(h);
    }
}

static uint32_t now_ms(void) {
    return (uint32_t)(xTaskGetTickCount() * portTICK_PERIOD_MS);
}
// Minimal Lightweight ILI9341 Driver (Zero extra RAM, fast SPI)
static void lcd_cmd(uint8_t cmd) {
    gpio_set_level(LCD_PIN_DC, 0);
    spi_transaction_t t = { .length = 8, .tx_buffer = &cmd };
    spi_device_polling_transmit(lcd_spi, &t);
}

static void lcd_data(const uint8_t *data, size_t len) {
    if (len == 0) return;
    gpio_set_level(LCD_PIN_DC, 1);
    spi_transaction_t t = { .length = len * 8, .tx_buffer = data };
    spi_device_polling_transmit(lcd_spi, &t);
}

static void lcd_set_backlight(uint8_t duty) {
    ledc_set_duty(LEDC_LOW_SPEED_MODE, LEDC_CHANNEL_0, duty);
    ledc_update_duty(LEDC_LOW_SPEED_MODE, LEDC_CHANNEL_0);
}

static void lcd_set_window(uint16_t x0, uint16_t y0, uint16_t x1, uint16_t y1) {
    uint8_t caset[4] = { x0 >> 8, x0 & 0xFF, x1 >> 8, x1 & 0xFF };
    uint8_t raset[4] = { y0 >> 8, y0 & 0xFF, y1 >> 8, y1 & 0xFF };
    lcd_cmd(0x2A); lcd_data(caset, 4);
    lcd_cmd(0x2B); lcd_data(raset, 4);
    lcd_cmd(0x2C);
}

static void lcd_fill_rect(uint16_t x, uint16_t y, uint16_t w, uint16_t h, uint16_t color) {
    if (x >= 320 || y >= 240) return;
    if (x + w > 320) w = 320 - x;
    if (y + h > 240) h = 240 - y;
    lcd_set_window(x, y, x + w - 1, y + h - 1);
    static uint16_t lineBuf[320];
    uint16_t swapped = (color >> 8) | (color << 8);
    for (int i = 0; i < w; i++) lineBuf[i] = swapped;
    for (int row = 0; row < h; row++) {
        lcd_data((uint8_t *)lineBuf, w * 2);
    }
}

// Compact 5x7 ASCII Font for Status Dashboard
static const uint8_t font5x7[][5] = {
    {0x00,0x00,0x00,0x00,0x00}, // ' ' (32)
    {0x00,0x00,0x5F,0x00,0x00}, // !
    {0x00,0x07,0x00,0x07,0x00}, // "
    {0x14,0x7F,0x14,0x7F,0x14}, // #
    {0x24,0x2A,0x7F,0x2A,0x12}, // $
    {0x23,0x13,0x08,0x64,0x62}, // %
    {0x36,0x49,0x55,0x22,0x50}, // &
    {0x00,0x05,0x03,0x00,0x00}, // '
    {0x00,0x1C,0x22,0x41,0x00}, // (
    {0x00,0x41,0x22,0x1C,0x00}, // )
    {0x14,0x08,0x3E,0x08,0x14}, // *
    {0x08,0x08,0x3E,0x08,0x08}, // +
    {0x00,0x50,0x30,0x00,0x00}, // ,
    {0x08,0x08,0x08,0x08,0x08}, // -
    {0x00,0x60,0x60,0x00,0x00}, // .
    {0x20,0x10,0x08,0x04,0x02}, // /
    {0x3E,0x51,0x49,0x45,0x3E}, // 0
    {0x00,0x42,0x7F,0x40,0x00}, // 1
    {0x42,0x61,0x51,0x49,0x46}, // 2
    {0x21,0x41,0x45,0x4B,0x31}, // 3
    {0x18,0x14,0x12,0x7F,0x10}, // 4
    {0x27,0x45,0x45,0x45,0x39}, // 5
    {0x3C,0x4A,0x49,0x49,0x30}, // 6
    {0x01,0x71,0x09,0x05,0x03}, // 7
    {0x36,0x49,0x49,0x49,0x36}, // 8
    {0x06,0x49,0x49,0x29,0x1E}, // 9
    {0x00,0x36,0x36,0x00,0x00}, // :
    {0x00,0x56,0x36,0x00,0x00}, // ;
    {0x08,0x14,0x22,0x41,0x00}, // <
    {0x14,0x14,0x14,0x14,0x14}, // =
    {0x00,0x41,0x22,0x14,0x08}, // >
    {0x02,0x01,0x51,0x09,0x06}, // ?
    {0x32,0x49,0x79,0x41,0x3E}, // @
    {0x7E,0x11,0x11,0x11,0x7E}, // A
    {0x7F,0x49,0x49,0x49,0x36}, // B
    {0x3E,0x41,0x41,0x41,0x22}, // C
    {0x7F,0x41,0x41,0x22,0x1C}, // D
    {0x7F,0x49,0x49,0x49,0x41}, // E
    {0x7F,0x09,0x09,0x09,0x01}, // F
    {0x3E,0x41,0x49,0x49,0x7A}, // G
    {0x7F,0x08,0x08,0x08,0x7F}, // H
    {0x00,0x41,0x7F,0x41,0x00}, // I
    {0x20,0x40,0x41,0x3F,0x01}, // J
    {0x7F,0x08,0x14,0x22,0x41}, // K
    {0x7F,0x40,0x40,0x40,0x40}, // L
    {0x7F,0x02,0x0C,0x02,0x7F}, // M
    {0x7F,0x04,0x08,0x10,0x7F}, // N
    {0x3E,0x41,0x41,0x41,0x3E}, // O
    {0x7F,0x09,0x09,0x09,0x06}, // P
    {0x3E,0x41,0x51,0x21,0x5E}, // Q
    {0x7F,0x09,0x19,0x29,0x46}, // R
    {0x46,0x49,0x49,0x49,0x31}, // S
    {0x01,0x01,0x7F,0x01,0x01}, // T
    {0x3F,0x40,0x40,0x40,0x3F}, // U
    {0x1F,0x20,0x40,0x20,0x1F}, // V
    {0x3F,0x40,0x38,0x40,0x3F}, // W
    {0x63,0x14,0x08,0x14,0x63}, // X
    {0x07,0x08,0x70,0x08,0x07}, // Y
    {0x61,0x51,0x49,0x45,0x43}, // Z
    {0x00,0x7F,0x41,0x41,0x00}, // [
    {0x02,0x04,0x08,0x10,0x20}, // backslash
    {0x00,0x41,0x41,0x7F,0x00}, // ]
    {0x04,0x02,0x01,0x02,0x04}, // ^
    {0x40,0x40,0x40,0x40,0x40}, // _
    {0x00,0x01,0x02,0x04,0x00}, // `
    {0x20,0x54,0x54,0x54,0x78}, // a
    {0x7F,0x48,0x44,0x44,0x38}, // b
    {0x38,0x44,0x44,0x44,0x20}, // c
    {0x38,0x44,0x44,0x48,0x7F}, // d
    {0x38,0x54,0x54,0x54,0x18}, // e
    {0x08,0x7E,0x09,0x01,0x02}, // f
    {0x0C,0x52,0x52,0x52,0x3E}, // g
    {0x7F,0x08,0x04,0x04,0x78}, // h
    {0x00,0x44,0x7D,0x40,0x00}, // i
    {0x20,0x40,0x44,0x3D,0x00}, // j
    {0x7F,0x10,0x28,0x44,0x00}, // k
    {0x00,0x41,0x7F,0x40,0x00}, // l
    {0x7C,0x04,0x18,0x04,0x78}, // m
    {0x7C,0x08,0x04,0x04,0x78}, // n
    {0x38,0x44,0x44,0x44,0x38}, // o
    {0x7C,0x14,0x14,0x14,0x08}, // p
    {0x08,0x14,0x14,0x18,0x7C}, // q
    {0x7C,0x08,0x04,0x04,0x08}, // r
    {0x48,0x54,0x54,0x54,0x20}, // s
    {0x04,0x3F,0x44,0x40,0x20}, // t
    {0x3C,0x40,0x40,0x20,0x7C}, // u
    {0x1C,0x20,0x40,0x20,0x1C}, // v
    {0x3C,0x40,0x30,0x40,0x3C}, // w
    {0x44,0x28,0x10,0x28,0x44}, // x
    {0x0C,0x50,0x50,0x50,0x3C}, // y
    {0x44,0x64,0x54,0x4C,0x44}, // z
    {0x00,0x08,0x36,0x41,0x00}, // {
    {0x00,0x00,0x7F,0x00,0x00}, // |
    {0x00,0x41,0x36,0x08,0x00}  // }
};

static void lcd_draw_char(uint16_t x, uint16_t y, char c, uint16_t fg, uint16_t bg, uint8_t scale) {
    if (c < 32 || c > 125) c = '?';
    const uint8_t *glyph = font5x7[c - 32];
    uint16_t w = 6 * scale;
    uint16_t h = 7 * scale;
    uint16_t fgSwap = (fg >> 8) | (fg << 8);
    uint16_t bgSwap = (bg >> 8) | (bg << 8);
    static uint16_t charBuf[12 * 14]; // Max scale = 2 (12x14 pixels)
    for (int row = 0; row < 7; row++) {
        for (int sy = 0; sy < scale; sy++) {
            int py = row * scale + sy;
            for (int col = 0; col < 6; col++) {
                bool on = (col < 5) && ((glyph[col] & (1 << row)) != 0);
                uint16_t pxColor = on ? fgSwap : bgSwap;
                for (int sx = 0; sx < scale; sx++) {
                    charBuf[py * w + (col * scale + sx)] = pxColor;
                }
            }
        }
    }
    lcd_set_window(x, y, x + w - 1, y + h - 1);
    lcd_data((uint8_t *)charBuf, w * h * 2);
}

static void lcd_draw_str(uint16_t x, uint16_t y, const char *s, uint16_t fg, uint16_t bg, uint8_t scale) {
    while (*s) {
        lcd_draw_char(x, y, *s++, fg, bg, scale);
        x += 6 * scale;
    }
}

static void lcd_init(void) {
    gpio_set_direction(LCD_PIN_DC, GPIO_MODE_OUTPUT);
    gpio_set_direction(LCD_PIN_RST, GPIO_MODE_OUTPUT);

    ledc_timer_config_t ledc_timer = {
        .speed_mode = LEDC_LOW_SPEED_MODE, .duty_resolution = LEDC_TIMER_8_BIT,
        .timer_num = LEDC_TIMER_0, .freq_hz = 44100, .clk_cfg = LEDC_AUTO_CLK
    };
    ledc_timer_config(&ledc_timer);
    ledc_channel_config_t ledc_channel = {
        .gpio_num = LCD_PIN_BL, .speed_mode = LEDC_LOW_SPEED_MODE,
        .channel = LEDC_CHANNEL_0, .timer_sel = LEDC_TIMER_0, .duty = 160, .hpoint = 0
    };
    ledc_channel_config(&ledc_channel);

    spi_bus_config_t buscfg = {
        .mosi_io_num = LCD_PIN_MOSI, .miso_io_num = -1, .sclk_io_num = LCD_PIN_SCLK,
        .quadwp_io_num = -1, .quadhd_io_num = -1, .max_transfer_sz = 320 * 2 * 8
    };
    spi_bus_initialize(SPI2_HOST, &buscfg, SPI_DMA_CH_AUTO);

    spi_device_interface_config_t devcfg = {
        .clock_speed_hz = 40 * 1000 * 1000, .mode = 0, .spics_io_num = -1, .queue_size = 7
    };
    spi_bus_add_device(SPI2_HOST, &devcfg, &lcd_spi);

    gpio_set_level(LCD_PIN_RST, 0); vTaskDelay(pdMS_TO_TICKS(20));
    gpio_set_level(LCD_PIN_RST, 1); vTaskDelay(pdMS_TO_TICKS(120));

    lcd_cmd(0x11); vTaskDelay(pdMS_TO_TICKS(120));
    uint8_t madctl = 0x28; // Landscape Rotation 3 (right-side up!)
    lcd_cmd(0x36); lcd_data(&madctl, 1);
    uint8_t pixfmt = 0x55; // 16-bit RGB565
    lcd_cmd(0x3A); lcd_data(&pixfmt, 1);
    lcd_cmd(0x29);
}

static void drawStatusScreen(bool keepAwake) {
    screenSleeping = false;
    wakeTimerMs = now_ms();
    lcd_set_backlight(160);
    lcd_fill_rect(0, 0, 320, 240, 0x0000);

    lcd_fill_rect(0, 0, 320, 36, 0x000F);
    lcd_draw_str(16, 11, "USB HUB + 2P BLE BRIDGE", 0xFFFF, 0x000F, 2);

    bool btConn = bleConnected;
    lastBleConn = btConn;
    lastUsbActive = usbActive;
    lastPadType = padType;

    lcd_draw_str(18, 50, btConn ? "BT : CONNECTED" : "BT : Waiting...",
                 btConn ? 0x07E0 : 0xFD20, 0x0000, 2);
    lcd_draw_str(18, 80, usbActive ? "P1 : USB HUB / HID ON" : "P1 : USB Hub Ready",
                 usbActive ? 0x07E0 : 0x07FF, 0x0000, 2);

    if (padType == 1)      lcd_draw_str(18, 110, "P2 : PS1 (IJKL + 7890)", 0x07E0, 0x0000, 2);
    else if (padType == 2) lcd_draw_str(18, 110, "P2 : SEGA (IJKL + ;'.,)", 0x07E0, 0x0000, 2);
    else                   lcd_draw_str(18, 110, "P2 : No Pad Connected", 0x7BEF, 0x0000, 2);

    lcd_fill_rect(16, 145, 288, 1, 0x7BEF);
    lcd_draw_str(18, 156, keepAwake ? "Screen Locked ON (ScrollLock to sleep)" : "Auto-sleep in 3s (ScrollLock to wake)",
                 0xFFE0, 0x0000, 1);
    lcd_draw_str(18, 182, "Screen : ScrollLock | SEL+TRI | MODE+X", 0xC618, 0x0000, 1);
    lcd_draw_str(18, 200, "Menu   : Ctrl+Alt+Esc | SEL+ST+L1+R1", 0xC618, 0x0000, 1);
    lcd_draw_str(18, 218, "Sega Menu: START+MODE+A+C", 0xC618, 0x0000, 1);
}

static void toggleScreenManual(void) {
    if (screenSleeping) {
        manualWake = true;
        drawStatusScreen(true);
    } else {
        manualWake = false;
        screenSleeping = true;
        lcd_set_backlight(0);
    }
}

static void returnToBootMenu(void) {
    const esp_partition_t *bootMenu = esp_partition_find_first(
        ESP_PARTITION_TYPE_APP, ESP_PARTITION_SUBTYPE_ANY, "boot-menu");
    if (bootMenu != NULL) {
        lcd_set_backlight(220);
        lcd_fill_rect(0, 0, 320, 240, 0x0000);
        lcd_draw_str(20, 105, "Returning to Menu...", 0x07FF, 0x0000, 2);
        vTaskDelay(pdMS_TO_TICKS(250));
        esp_ota_set_boot_partition(bootMenu);
        esp_restart();
    }
}
// NimBLE Composite HID Descriptor: Report ID 1 = Keyboard (8B), Report ID 2 = Mouse (4B: btn, dx, dy, wheel)
static const uint8_t hid_report_map[] = {
    // Keyboard (Report ID 1)
    0x05, 0x01, 0x09, 0x06, 0xA1, 0x01,
    0x85, 0x01,
    0x05, 0x07, 0x19, 0xE0, 0x29, 0xE7, 0x15, 0x00, 0x25, 0x01,
    0x75, 0x01, 0x95, 0x08, 0x81, 0x02,
    0x95, 0x01, 0x75, 0x08, 0x81, 0x01,
    0x95, 0x06, 0x75, 0x08, 0x15, 0x00, 0x25, 0x65,
    0x05, 0x07, 0x19, 0x00, 0x29, 0x65, 0x81, 0x00,
    0xC0,
    // Mouse (Report ID 2)
    0x05, 0x01, 0x09, 0x02, 0xA1, 0x01,
    0x85, 0x02,
    0x09, 0x01, 0xA1, 0x00,
    0x05, 0x09, 0x19, 0x01, 0x29, 0x03, 0x15, 0x00, 0x25, 0x01,
    0x95, 0x03, 0x75, 0x01, 0x81, 0x02,
    0x95, 0x01, 0x75, 0x05, 0x81, 0x01,
    0x05, 0x01, 0x09, 0x30, 0x09, 0x31, 0x09, 0x38,
    0x15, 0x81, 0x25, 0x7F, 0x75, 0x08, 0x95, 0x03, 0x81, 0x06,
    0xC0, 0xC0,
    // Consumer Control (Report ID 3 -> Android Home Screen on Middle Wheel Click)
    0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01,
    0x85, 0x03,
    0x19, 0x00, 0x2A, 0x3C, 0x02, 0x15, 0x00, 0x26, 0x3C, 0x02,
    0x75, 0x10, 0x95, 0x01, 0x81, 0x00,
    0xC0
};

static const uint8_t hid_info_val[4] = { 0x11, 0x01, 0x00, 0x03 };
static const uint8_t rep_ref_kb[2]   = { 0x01, 0x01 };
static const uint8_t rep_ref_ms[2]   = { 0x02, 0x01 };
static const uint8_t rep_ref_cs[2]   = { 0x03, 0x01 };
static uint8_t hid_proto_mode = 1;
static uint8_t hid_ctrl_point = 0;

static int gatt_chr_access(uint16_t conn_handle, uint16_t attr_handle,
                           struct ble_gatt_access_ctxt *ctxt, void *arg) {
    uint16_t uuid16 = ble_uuid_u16(ctxt->chr->uuid);
    if (uuid16 == 0x2A4A) return os_mbuf_append(ctxt->om, hid_info_val, sizeof(hid_info_val)) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    if (uuid16 == 0x2A4B) return os_mbuf_append(ctxt->om, hid_report_map, sizeof(hid_report_map)) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    if (uuid16 == 0x2A4E) {
        if (ctxt->op == BLE_GATT_ACCESS_OP_READ_CHR) return os_mbuf_append(ctxt->om, &hid_proto_mode, 1) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
        uint16_t len; ble_hs_mbuf_to_flat(ctxt->om, &hid_proto_mode, 1, &len); return 0;
    }
    if (uuid16 == 0x2A4C) {
        uint16_t len; ble_hs_mbuf_to_flat(ctxt->om, &hid_ctrl_point, 1, &len); return 0;
    }
    if (uuid16 == 0x2A4D) {
        uint8_t zero[8] = {0};
        return os_mbuf_append(ctxt->om, zero, (attr_handle == kbInputHandle) ? 8 : 4) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    }
    return 0;
}

static int gatt_dsc_access(uint16_t conn_handle, uint16_t attr_handle,
                           struct ble_gatt_access_ctxt *ctxt, void *arg) {
    const uint8_t *ref = (const uint8_t *)arg;
    return os_mbuf_append(ctxt->om, ref, 2) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
}
static const uint8_t pnp_id_val[7]  = { 0x02, 0xE5, 0x02, 0xCD, 0xAB, 0x01, 0x00 }; // USB Vendor Espressif
static const uint8_t batt_lvl_val   = 100;

static int dev_info_access(uint16_t conn_handle, uint16_t attr_handle,
                           struct ble_gatt_access_ctxt *ctxt, void *arg) {
    uint16_t uuid16 = ble_uuid_u16(ctxt->chr->uuid);
    if (uuid16 == 0x2A50) return os_mbuf_append(ctxt->om, pnp_id_val, sizeof(pnp_id_val)) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    if (uuid16 == 0x2A19) return os_mbuf_append(ctxt->om, &batt_lvl_val, 1) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    return 0;
}
static const struct ble_gatt_svc_def gatt_svcs[] = {
    {
        .type = BLE_GATT_SVC_TYPE_PRIMARY,
        .uuid = BLE_UUID16_DECLARE(0x1812),
        .characteristics = (struct ble_gatt_chr_def[]) {
            { .uuid = BLE_UUID16_DECLARE(0x2A4A), .access_cb = gatt_chr_access, .flags = BLE_GATT_CHR_F_READ },
            { .uuid = BLE_UUID16_DECLARE(0x2A4B), .access_cb = gatt_chr_access, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_READ_ENC },
            { .uuid = BLE_UUID16_DECLARE(0x2A4E), .access_cb = gatt_chr_access, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_WRITE_NO_RSP },
            { .uuid = BLE_UUID16_DECLARE(0x2A4C), .access_cb = gatt_chr_access, .flags = BLE_GATT_CHR_F_WRITE_NO_RSP },
            {
                .uuid = BLE_UUID16_DECLARE(0x2A4D), .access_cb = gatt_chr_access,
                .val_handle = &kbInputHandle, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_READ_ENC | BLE_GATT_CHR_F_NOTIFY,
                .descriptors = (struct ble_gatt_dsc_def[]) {
                    { .uuid = BLE_UUID16_DECLARE(0x2908), .att_flags = BLE_ATT_F_READ, .access_cb = gatt_dsc_access, .arg = (void *)rep_ref_kb },
                    { 0 }
                }
            },
            {
                .uuid = BLE_UUID16_DECLARE(0x2A4D), .access_cb = gatt_chr_access,
                .val_handle = &mouseInputHandle, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_READ_ENC | BLE_GATT_CHR_F_NOTIFY,
                .descriptors = (struct ble_gatt_dsc_def[]) {
                    { .uuid = BLE_UUID16_DECLARE(0x2908), .att_flags = BLE_ATT_F_READ, .access_cb = gatt_dsc_access, .arg = (void *)rep_ref_ms },
                    { 0 }
                }
            },
            { 0 }
        }
    },
    {
        .type = BLE_GATT_SVC_TYPE_PRIMARY,
        .uuid = BLE_UUID16_DECLARE(0x180A),
        .characteristics = (struct ble_gatt_chr_def[]) {
            { .uuid = BLE_UUID16_DECLARE(0x2A50), .access_cb = dev_info_access, .flags = BLE_GATT_CHR_F_READ },
            { 0 }
        }
    },
    {
        .type = BLE_GATT_SVC_TYPE_PRIMARY,
        .uuid = BLE_UUID16_DECLARE(0x180F),
        .characteristics = (struct ble_gatt_chr_def[]) {
            { .uuid = BLE_UUID16_DECLARE(0x2A19), .access_cb = dev_info_access, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_NOTIFY },
            { 0 }
        }
    },
    { 0 }
            {
                .uuid = BLE_UUID16_DECLARE(0x2A4D), .access_cb = gatt_chr_access,
                .val_handle = &consumerInputHandle, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_READ_ENC | BLE_GATT_CHR_F_NOTIFY,
                .descriptors = (struct ble_gatt_dsc_def[]) {
                    { .uuid = BLE_UUID16_DECLARE(0x2908), .att_flags = BLE_ATT_F_READ, .access_cb = gatt_dsc_access, .arg = (void *)rep_ref_cs },
                    { 0 }
                }
            },
            { 0 }
};
static void sendMergedKeyboardBle(void) {
    if (!bleConnected || !kbNotifyEnabled || bleConnHandle == BLE_HS_CONN_HANDLE_NONE) return;
    uint8_t rep[8] = {0};
    rep[0] = usbMod | padMod;
    int idx = 2;
    for (int i = 0; i < 6 && idx < 8; i++) {
        if (usbKeys[i] != 0) rep[idx++] = usbKeys[i];
    }
    for (int i = 0; i < 6 && idx < 8; i++) {
        if (padKeys[i] != 0) rep[idx++] = padKeys[i];
    }
    if (memcmp(rep, lastSentKbReport, 8) == 0) return;
    memcpy(lastSentKbReport, rep, 8);
    struct os_mbuf *om = ble_hs_mbuf_from_flat(rep, 8);
    if (om) ble_gatts_notify_custom(bleConnHandle, kbInputHandle, om);
}

static void sendHomeBle(bool pressed) {
    if (!bleConnected || !consumerNotifyEnabled || bleConnHandle == BLE_HS_CONN_HANDLE_NONE) return;
    uint16_t usage = pressed ? 0x0223 : 0x0000; // 0x0223 = AC Home
    uint8_t rep[2] = { (uint8_t)(usage & 0xFF), (uint8_t)(usage >> 8) };
    struct os_mbuf *om = ble_hs_mbuf_from_flat(rep, 2);
    if (om) ble_gatts_notify_custom(bleConnHandle, consumerInputHandle, om);
}

static void sendMouseBle(uint8_t buttons, int8_t dx, int8_t dy, int8_t wheel) {
    if (!bleConnected || !mouseNotifyEnabled || bleConnHandle == BLE_HS_CONN_HANDLE_NONE) return;
    static bool prevWheelBtn = false;
    bool wheelBtn = (buttons & 0x04) != 0;
    if (wheelBtn != prevWheelBtn) {
        prevWheelBtn = wheelBtn;
        sendHomeBle(wheelBtn);
    }
    uint8_t rep[4] = { buttons & 0x03, (uint8_t)dx, (uint8_t)dy, (uint8_t)wheel };
    struct os_mbuf *om = ble_hs_mbuf_from_flat(rep, 4);
    if (om) ble_gatts_notify_custom(bleConnHandle, mouseInputHandle, om);
}

static void ble_start_adv(void);

static int ble_gap_event(struct ble_gap_event *event, void *arg) {
    switch (event->type) {
        case BLE_GAP_EVENT_CONNECT:
            if (event->connect.status == 0) {
                bleConnected = true;
                bleConnHandle = event->connect.conn_handle;
            } else {
                ble_start_adv();
            }
            break;
        case BLE_GAP_EVENT_DISCONNECT:
            bleConnected = false;
            kbNotifyEnabled = false;
            mouseNotifyEnabled = false;
            bleConnHandle = BLE_HS_CONN_HANDLE_NONE;
            ble_start_adv();
            break;
         case BLE_GAP_EVENT_SUBSCRIBE:
            if (event->subscribe.attr_handle == kbInputHandle) kbNotifyEnabled = event->subscribe.cur_notify;
            if (event->subscribe.attr_handle == mouseInputHandle) mouseNotifyEnabled = event->subscribe.cur_notify;
            if (event->subscribe.attr_handle == consumerInputHandle) consumerNotifyEnabled = event->subscribe.cur_notify;
            break;
        case BLE_GAP_EVENT_ENC_CHANGE:
            if (event->enc_change.status == 0) {
                save_hub_bond_to_nvs();
            }
            break;
                case BLE_GAP_EVENT_ADV_COMPLETE:
            ble_start_adv();
            break;
        case BLE_GAP_EVENT_REPEAT_PAIRING: {
            struct ble_gap_conn_desc desc;
            ble_gap_conn_find(event->repeat_pairing.conn_handle, &desc);
            ble_store_util_delete_peer(&desc.peer_id_addr);
            return BLE_GAP_REPEAT_PAIRING_RETRY;
        }
        default:
            break;
    }
    return 0;
}

static void ble_start_adv(void) {
    struct ble_hs_adv_fields fields = {0};
    fields.flags = BLE_HS_ADV_F_DISC_GEN | BLE_HS_ADV_F_BREDR_UNSUP;
    fields.appearance = 0x03C1; // HID Keyboard/Mouse
    fields.appearance_is_present = 1;
    const char *name = "ESP32 USB Hub BLE";
    fields.name = (uint8_t *)name;
    fields.name_len = strlen(name);
    fields.name_is_complete = 1;
    ble_uuid16_t uuids[] = { BLE_UUID16_INIT(0x1812) };
    fields.uuids16 = uuids;
    fields.num_uuids16 = 1;
    fields.uuids16_is_complete = 1;
    ble_gap_adv_set_fields(&fields);

    struct ble_gap_adv_params adv_params = {0};
    adv_params.conn_mode = BLE_GAP_CONN_MODE_UND;
    adv_params.disc_mode = BLE_GAP_DISC_MODE_GEN;
    ble_gap_adv_start(BLE_OWN_ADDR_PUBLIC, NULL, BLE_HS_FOREVER, &adv_params, ble_gap_event, NULL);
}

static void ble_on_sync(void) {
    ble_hs_util_ensure_addr(0);
    restore_hub_bond_from_nvs();
    ble_start_adv();
}

static void nimble_host_task(void *param) {
    nimble_port_run();
    nimble_port_freertos_deinit();
}
static hid_host_device_handle_t kb_dev_handle = NULL;
static uint8_t kbLedState = 0;
static void processUsbKeyboard(uint8_t modifier, const uint8_t *keycode) {
    usbActive = true;
    bool ctrl = (modifier & 0x11) != 0;
    bool alt  = (modifier & 0x44) != 0;

    for (int i = 0; i < 6; i++) {
        uint8_t code = keycode[i];
        if (code == 0) continue;
        bool wasHeld = false;
        for (int j = 0; j < 6; j++) {
            if (prevKeys[j] == code) { wasHeld = true; break; }
        }
        if (!wasHeld) {
            if (ctrl && alt && code == 0x29) menuReturnRequested = true;
            if (code == 0x47) { screenToggleRequested = true; kbLedState ^= 0x04; ledUpdatePending = true; }
            if (code == 0x53) { kbLedState ^= 0x01; ledUpdatePending = true; }
            if (code == 0x39) { kbLedState ^= 0x02; ledUpdatePending = true; }
        }
    }
    memcpy(prevKeys, keycode, 6);

    usbMod = modifier;
    int out = 0;
    memset(usbKeys, 0, 6);
    for (int i = 0; i < 6; i++) {
        if (keycode[i] != 0 && keycode[i] != 0x47) usbKeys[out++] = keycode[i];
    }
    sendMergedKeyboardBle();
}

static void processUsbMouse(uint8_t buttons, int8_t dx, int8_t dy, int8_t wheel) {
    usbActive = true;
    if (buttons != prevMouseButtons || dx != 0 || dy != 0 || wheel != 0) {
        prevMouseButtons = buttons;
        sendMouseBle(buttons, dx, dy, wheel);
    }
}


static void hid_host_interface_callback(hid_host_device_handle_t hid_device_handle,
                                        const hid_host_interface_event_t event, void *arg) {
    uint8_t data[64] = {0};
    size_t len = 0;
    hid_host_dev_params_t params;
    hid_host_device_get_params(hid_device_handle, &params);

    if (event == HID_HOST_INTERFACE_EVENT_INPUT_REPORT) {
        if (event == HID_HOST_INTERFACE_EVENT_INPUT_REPORT) {
        hid_host_device_get_raw_input_report_data(hid_device_handle, data, sizeof(data), &len);
        if (params.proto == HID_PROTOCOL_KEYBOARD || len == 8) {
            kb_dev_handle = hid_device_handle;
            if (len >= 8) processUsbKeyboard(data[0], &data[2]);
        } else if (params.proto == HID_PROTOCOL_MOUSE && len >= 3) {
            if (len == 4) {
                processUsbMouse(data[0], (int8_t)data[1], (int8_t)data[2], (int8_t)data[3]);
            } else if (len == 5) {
                processUsbMouse(data[1], (int8_t)data[2], (int8_t)data[3], (int8_t)data[4]);
            } else {
                processUsbMouse(data[0], (int8_t)data[1], (int8_t)data[2], (len >= 6) ? (int8_t)data[5] : 0);
            }
        }
    } else if (event == HID_HOST_INTERFACE_EVENT_DISCONNECTED) {
        if (hid_device_handle == kb_dev_handle) kb_dev_handle = NULL;
        hid_host_device_close(hid_device_handle);
        }
}

static void hid_host_device_event(hid_host_device_handle_t hid_device_handle,
                                  const hid_host_driver_event_t event, void *arg) {
    if (event == HID_HOST_DRIVER_EVENT_CONNECTED) {
        const hid_host_device_config_t cfg = { .callback = hid_host_interface_callback, .callback_arg = NULL };
        if (hid_host_device_open(hid_device_handle, &cfg) == ESP_OK) {
            hid_host_dev_params_t params;
            if (hid_host_device_get_params(hid_device_handle, &params) == ESP_OK) {
                // Force Boot Protocol ONLY on keyboard (never on mouse, so scroll wheel stays active!)
                if (params.sub_class == HID_SUBCLASS_BOOT_INTERFACE && params.proto == HID_PROTOCOL_KEYBOARD) {
                    hid_class_request_set_protocol(hid_device_handle, HID_REPORT_PROTOCOL_BOOT);
                    hid_class_request_set_idle(hid_device_handle, 0, 0);
                }
            }
            hid_host_device_start(hid_device_handle);
            usbActive = true;
        }
    }
}

static void usb_lib_task(void *arg) {
    while (1) {
        uint32_t flags;
        usb_host_lib_handle_events(portMAX_DELAY, &flags);
    }
}

static void setPsxPinModes(void) {
    gpio_set_direction(PIN_PSX_DAT, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_PSX_DAT, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_PSX_CMD, GPIO_MODE_OUTPUT);
    gpio_set_direction(PIN_PSX_ATT, GPIO_MODE_OUTPUT);
    gpio_set_direction(PIN_PSX_CLK, GPIO_MODE_OUTPUT);
    gpio_set_level(PIN_PSX_ATT, 1);
    gpio_set_level(PIN_PSX_CLK, 1);
    gpio_set_level(PIN_PSX_CMD, 1);

    gpio_set_direction(PIN_SEGA_BA, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_SEGA_BA, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_SEGA_CS, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_SEGA_CS, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_SEGA_SEL, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_SEGA_SEL, GPIO_PULLUP_ONLY);
}

static void setSegaPinModes(void) {
    gpio_set_direction(PIN_PSX_DAT, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_PSX_DAT, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_PSX_CMD, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_PSX_CMD, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_PSX_ATT, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_PSX_ATT, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_PSX_CLK, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_PSX_CLK, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_SEGA_BA, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_SEGA_BA, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_SEGA_CS, GPIO_MODE_INPUT);
    gpio_set_pull_mode(PIN_SEGA_CS, GPIO_PULLUP_ONLY);
    gpio_set_direction(PIN_SEGA_SEL, GPIO_MODE_OUTPUT);
    gpio_set_level(PIN_SEGA_SEL, 1);
}

static uint8_t psxTransfer(uint8_t outByte) {
    uint8_t inByte = 0;
    for (int i = 0; i < 8; i++) {
        gpio_set_level(PIN_PSX_CMD, (outByte >> i) & 1);
        gpio_set_level(PIN_PSX_CLK, 0);
        ets_delay_us(10);
        if (gpio_get_level(PIN_PSX_DAT)) inByte |= (1 << i);
        gpio_set_level(PIN_PSX_CLK, 1);
        ets_delay_us(10);
    }
    ets_delay_us(15);
    return inByte;
}

static bool tryPsxPoll(void) {
    setPsxPinModes();
    ets_delay_us(15);
    gpio_set_level(PIN_PSX_ATT, 0);
    ets_delay_us(15);
    psxData[0] = psxTransfer(0x01);
    psxData[1] = psxTransfer(0x42);
    psxData[2] = psxTransfer(0x00);
    psxData[3] = psxTransfer(0x00);
    psxData[4] = psxTransfer(0x00);
    if ((psxData[1] & 0xF0) == 0x70) {
        for (int i = 5; i < 9; i++) psxData[i] = psxTransfer(0x00);
    } else {
        psxData[5] = psxData[6] = psxData[7] = psxData[8] = 128;
    }
    gpio_set_level(PIN_PSX_ATT, 1);

    if (psxData[2] == 0x5A) {
        uint16_t raw = ~((uint16_t)psxData[3] | ((uint16_t)psxData[4] << 8));
        btnCurr = raw;
        btnCurr32 = raw;
        if ((psxData[1] & 0xF0) == 0x70) {
            if (psxData[8] < 60)  btnCurr32 |= BTN_UP;
            if (psxData[8] > 195) btnCurr32 |= BTN_DOWN;
            if (psxData[7] < 60)  btnCurr32 |= BTN_LEFT;
            if (psxData[7] > 195) btnCurr32 |= BTN_RIGHT;
            if (psxData[6] < 60)  btnCurr32 |= BTN_RS_UP;
            if (psxData[6] > 195) btnCurr32 |= BTN_RS_DOWN;
            if (psxData[5] < 60)  btnCurr32 |= BTN_RS_LEFT;
            if (psxData[5] > 195) btnCurr32 |= BTN_RS_RIGHT;
        }
        return true;
    }
    return false;
}

static bool trySegaPoll(void) {
    setSegaPinModes();
    gpio_set_level(PIN_SEGA_SEL, 1); ets_delay_us(15);
    bool up1 = !gpio_get_level(PIN_PSX_DAT), down1 = !gpio_get_level(PIN_PSX_CMD);
    bool left1 = !gpio_get_level(PIN_PSX_ATT), right1 = !gpio_get_level(PIN_PSX_CLK);
    bool btnB = !gpio_get_level(PIN_SEGA_BA), btnC = !gpio_get_level(PIN_SEGA_CS);

    gpio_set_level(PIN_SEGA_SEL, 0); ets_delay_us(15);
    bool left0 = !gpio_get_level(PIN_PSX_ATT), right0 = !gpio_get_level(PIN_PSX_CLK);
    bool btnA = !gpio_get_level(PIN_SEGA_BA), start = !gpio_get_level(PIN_SEGA_CS);
    if (!(left0 && right0)) return false;

    gpio_set_level(PIN_SEGA_SEL, 1); ets_delay_us(12);
    gpio_set_level(PIN_SEGA_SEL, 0); ets_delay_us(12);
    gpio_set_level(PIN_SEGA_SEL, 1); ets_delay_us(12);
    gpio_set_level(PIN_SEGA_SEL, 0); ets_delay_us(12);
    bool is6 = (!gpio_get_level(PIN_PSX_DAT) && !gpio_get_level(PIN_PSX_CMD));

    gpio_set_level(PIN_SEGA_SEL, 1); ets_delay_us(12);
    bool btnZ = false, btnY = false, btnX = false, mode = false;
    if (is6) {
        btnZ = !gpio_get_level(PIN_PSX_DAT); btnY = !gpio_get_level(PIN_PSX_CMD);
        btnX = !gpio_get_level(PIN_PSX_ATT); mode = !gpio_get_level(PIN_PSX_CLK);
    }

        uint16_t m = 0;
    if (up1) m |= BTN_UP;
    if (down1) m |= BTN_DOWN;
    if (left1) m |= BTN_LEFT;
    if (right1) m |= BTN_RIGHT;
    if (btnA) m |= BTN_CROSS;
    if (btnB) m |= BTN_CIRCLE;
    if (btnC) m |= BTN_SQUARE;
    if (btnX) m |= BTN_TRIANGLE;
    if (btnY) m |= BTN_L1;
    if (btnZ) m |= BTN_R1;
    if (start) m |= BTN_START;
    if (mode) m |= BTN_SELECT;
    btnCurr = m;
    return true;
}

static int pollController(void) {
    btnPrev = btnCurr;
    if (tryPsxPoll()) { padType = 1; return 1; }
    if (trySegaPoll()) { btnCurr32 = btnCurr; padType = 2; return 2; }
    btnCurr = 0; btnCurr32 = 0; padType = 0;
    return 0;
}

static const struct { uint32_t mask; uint8_t key; } p2Binds[20] = {
    { BTN_UP, 0x0C }, { BTN_DOWN, 0x0E }, { BTN_LEFT, 0x0D }, { BTN_RIGHT, 0x0F },
    { BTN_CROSS, 0x33 }, { BTN_CIRCLE, 0x34 }, { BTN_SQUARE, 0x36 }, { BTN_TRIANGLE, 0x37 },
    { BTN_L1, 0x18 }, { BTN_R1, 0x12 }, { BTN_L2, 0x13 }, { BTN_R2, 0x2F },
    { BTN_SELECT, 0x30 }, { BTN_START, 0x11 }, { BTN_L3, 0x38 }, { BTN_R3, 0x2E },
    { BTN_RS_UP, 0x24 }, { BTN_RS_DOWN, 0x25 }, { BTN_RS_LEFT, 0x26 }, { BTN_RS_RIGHT, 0x27 }
};

static void syncPadKeys(uint32_t mask) {
    if (mask == padSentMask32) return;
    padSentMask32 = mask;
    memset(padKeys, 0, 6);
    int out = 0;
    for (int i = 0; i < 20 && out < 6; i++) {
        if (mask & p2Binds[i].mask) padKeys[out++] = p2Binds[i].key;
    }
    sendMergedKeyboardBle();
}

void app_main(void) {
    esp_err_t ret = nvs_flash_init();
    if (ret == ESP_ERR_NVS_NO_FREE_PAGES || ret == ESP_ERR_NVS_NEW_VERSION_FOUND) {
        nvs_flash_erase();
        nvs_flash_init();
    }

    uint8_t bleMac[6] = {0x02, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E};
    esp_iface_mac_addr_set(bleMac, ESP_MAC_BT);

    lcd_init();

        // Start NimBLE HID (RAM-only bonding via CONFIG_BT_NIMBLE_NVS_PERSIST=n -> never unpairs 0x4C0000!)
    nimble_port_init();
    ble_hs_cfg.sync_cb = ble_on_sync;
    ble_hs_cfg.sm_io_cap = BLE_SM_IO_CAP_NO_IO;
    ble_hs_cfg.sm_bonding = 1;
    ble_hs_cfg.sm_mitm = 0;
    ble_hs_cfg.sm_sc = 1;
    ble_hs_cfg.sm_our_key_dist = BLE_SM_PAIR_KEY_DIST_ENC;
    ble_hs_cfg.sm_their_key_dist = BLE_SM_PAIR_KEY_DIST_ENC;
    ble_store_config_init();
    ble_svc_gap_init();
    ble_svc_gatt_init();
    ble_gatts_count_cfg(gatt_svcs);
ble_gatts_add_svcs(gatt_svcs);
ble_svc_gap_device_name_set("ESP32 USB Hub BLE");
nimble_port_freertos_init(nimble_host_task);
// Start Native ESP-IDF USB Host with USB 2.0 Hub Support
const usb_host_config_t host_cfg = { .skip_phy_setup = false, .intr_flags = ESP_INTR_FLAG_LEVEL1 };
if (usb_host_install(&host_cfg) == ESP_OK) {
xTaskCreatePinnedToCore(usb_lib_task, "usb_lib", 4096, NULL, 2, NULL, 0);
const hid_host_driver_config_t hid_cfg = {
.create_background_task = true, .task_priority = 5,
.stack_size = 4096, .core_id = 0, .callback = hid_host_device_event, .callback_arg = NULL
};
hid_host_install(&hid_cfg);
}
pollController();
drawStatusScreen(false);
while (1) {
if (menuReturnRequested) { menuReturnRequested = false; returnToBootMenu(); }
if (screenToggleRequested) { screenToggleRequested = false; toggleScreenManual(); }
if (bleConnected != lastBleConn || usbActive != lastUsbActive) {
manualWake = false;
drawStatusScreen(false);
if (ledUpdatePending && kb_dev_handle != NULL) {
ledUpdatePending = false;
hid_class_request_set_report(kb_dev_handle, HID_REPORT_TYPE_OUTPUT, 0, &kbLedState, 1);
}
if (!screenSleeping && !manualWake && (now_ms() - wakeTimerMs > 3000)) {
screenSleeping = true;
lcd_set_backlight(0);
}
int curPad = pollController();
if (curPad != lastPadType) {
manualWake = false;
drawStatusScreen(false);
}
if (curPad > 0) {
if ((btnCurr & BTN_SELECT) && (btnCurr & BTN_TRIANGLE) && !(btnPrev & BTN_TRIANGLE)) toggleScreenManual();
bool exitPsx = (curPad == 1 && (btnCurr & (BTN_SELECT|BTN_START|BTN_L1|BTN_R1)) == (BTN_SELECT|BTN_START|BTN_L1|BTN_R1));
bool exitSega = (curPad == 2 && (btnCurr & (BTN_SELECT|BTN_START|BTN_CROSS|BTN_SQUARE)) == (BTN_SELECT|BTN_START|BTN_CROSS|BTN_SQUARE));
if (exitPsx || exitSega) returnToBootMenu();
syncPadKeys(btnCurr32);
} else {
syncPadKeys(0);
}
vTaskDelay(pdMS_TO_TICKS(10));
}
}
