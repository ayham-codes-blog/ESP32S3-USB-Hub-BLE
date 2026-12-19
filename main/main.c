#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "freertos/FreeRTOS.h"
#include "freertos/task.h"
#include "freertos/queue.h"
#include "freertos/semphr.h"
#include "esp_log.h"
#include "esp_system.h"
#include "esp_ota_ops.h"
#include "esp_partition.h"
#include "esp_mac.h"
#include "nvs_flash.h"
#include "nvs.h"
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

#define LCD_PIN_MOSI 12
#define LCD_PIN_SCLK 48
#define LCD_PIN_DC   47
#define LCD_PIN_RST  3
#define LCD_PIN_BL   39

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

static uint16_t kbInputHandle = 0;
static uint16_t mouseInputHandle = 0;
static bool kbNotifyEnabled = false;
static bool mouseNotifyEnabled = false;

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

static const char *TAG = "usb_ble";
static hid_host_device_handle_t volatile kb_dev_handle = NULL;
static hid_host_device_handle_t volatile mouse_dev_handle = NULL;
static QueueHandle_t hidDevQueue = NULL;
static SemaphoreHandle_t bleTxLock = NULL;
static volatile bool statusDirty = false;
static uint8_t mouseMod = 0;   // GUI + Enter while middle button is held (Android Home)
static uint8_t mouseKey = 0;
static uint8_t kbLedState = 0;
static volatile bool ledUpdatePending = false;

static uint32_t now_ms(void) {
    return (uint32_t)(xTaskGetTickCount() * portTICK_PERIOD_MS);
}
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

static const uint8_t font5x7[][5] = {
    {0x00,0x00,0x00,0x00,0x00},{0x00,0x00,0x5F,0x00,0x00},{0x00,0x07,0x00,0x07,0x00},
    {0x14,0x7F,0x14,0x7F,0x14},{0x24,0x2A,0x7F,0x2A,0x12},{0x23,0x13,0x08,0x64,0x62},
    {0x36,0x49,0x55,0x22,0x50},{0x00,0x05,0x03,0x00,0x00},{0x00,0x1C,0x22,0x41,0x00},
    {0x00,0x41,0x22,0x1C,0x00},{0x14,0x08,0x3E,0x08,0x14},{0x08,0x08,0x3E,0x08,0x08},
    {0x00,0x50,0x30,0x00,0x00},{0x08,0x08,0x08,0x08,0x08},{0x00,0x60,0x60,0x00,0x00},
    {0x20,0x10,0x08,0x04,0x02},{0x3E,0x51,0x49,0x45,0x3E},{0x00,0x42,0x7F,0x40,0x00},
    {0x42,0x61,0x51,0x49,0x46},{0x21,0x41,0x45,0x4B,0x31},{0x18,0x14,0x12,0x7F,0x10},
    {0x27,0x45,0x45,0x45,0x39},{0x3C,0x4A,0x49,0x49,0x30},{0x01,0x71,0x09,0x05,0x03},
    {0x36,0x49,0x49,0x49,0x36},{0x06,0x49,0x49,0x29,0x1E},{0x00,0x36,0x36,0x00,0x00},
    {0x00,0x56,0x36,0x00,0x00},{0x08,0x14,0x22,0x41,0x00},{0x14,0x14,0x14,0x14,0x14},
    {0x00,0x41,0x22,0x14,0x08},{0x02,0x01,0x51,0x09,0x06},{0x32,0x49,0x79,0x41,0x3E},
    {0x7E,0x11,0x11,0x11,0x7E},{0x7F,0x49,0x49,0x49,0x36},{0x3E,0x41,0x41,0x41,0x22},
    {0x7F,0x41,0x41,0x22,0x1C},{0x7F,0x49,0x49,0x49,0x41},{0x7F,0x09,0x09,0x09,0x01},
    {0x3E,0x41,0x49,0x49,0x7A},{0x7F,0x08,0x08,0x08,0x7F},{0x00,0x41,0x7F,0x41,0x00},
    {0x20,0x40,0x41,0x3F,0x01},{0x7F,0x08,0x14,0x22,0x41},{0x7F,0x40,0x40,0x40,0x40},
    {0x7F,0x02,0x0C,0x02,0x7F},{0x7F,0x04,0x08,0x10,0x7F},{0x3E,0x41,0x41,0x41,0x3E},
    {127,9,9,9,6},{62,65,81,33,94},{127,9,25,41,70},
    {70,73,73,73,49},{1,1,127,1,1},{63,64,64,64,63},
    {31,32,64,32,31},{63,64,56,64,63},{99,20,8,20,99},
    {7,8,112,8,7},{97,81,73,69,67},{0,127,65,65,0},
    {2,4,8,16,32},{0,65,65,127,0},{4,2,1,2,4},
    {64,64,64,64,64},{0,1,2,4,0},{32,84,84,84,120},
    {127,72,68,68,56},{56,68,68,68,32},{56,68,68,72,127},
    {56,84,84,84,24},{8,126,9,1,2},{12,82,82,82,62},
    {127,8,4,4,120},{0,68,125,64,0},{32,64,68,61,0},
    {127,16,40,68,0},{0,65,127,64,0},{124,4,24,4,120},
    {124,8,4,4,120},{56,68,68,68,56},{124,20,20,20,8},
    {8,20,20,24,124},{124,8,4,4,8},{72,84,84,84,32},
    {4,63,68,64,32},{60,64,64,32,124},{28,32,64,32,28},
    {60,64,48,64,60},{68,40,16,40,68},{12,80,80,80,60},
    {68,100,84,76,68},{0,8,54,65,0},{0,0,127,0,0},
    {0,65,54,8,0}
};
static void lcd_draw_char(uint16_t x, uint16_t y, char c, uint16_t fg, uint16_t bg, uint8_t scale) {
    if (c < 32 || c > 125) c = '?';
    const uint8_t *glyph = font5x7[c - 32];
    uint16_t w = 6 * scale;
    uint16_t h = 7 * scale;
    uint16_t fgSwap = (fg >> 8) | (fg << 8);
    uint16_t bgSwap = (bg >> 8) | (bg << 8);
    static uint16_t charBuf[12 * 14];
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
    uint8_t madctl = 0x28;
    lcd_cmd(0x36); lcd_data(&madctl, 1);
    uint8_t pixfmt = 0x55;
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
    lcd_draw_str(18, 80, kb_dev_handle ? "KB : OK" : "KB : --",
                 kb_dev_handle ? 0x07E0 : 0x07FF, 0x0000, 2);
    lcd_draw_str(162, 80, mouse_dev_handle ? "MOUSE : OK" : "MOUSE : --",
                 mouse_dev_handle ? 0x07E0 : 0x07FF, 0x0000, 2);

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
// Composite HID descriptor: Report ID 1 = Keyboard (8B), Report ID 2 = Mouse (4B)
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
};

static const uint8_t hid_info_val[4] = { 0x11, 0x01, 0x00, 0x03 };
static const uint8_t rep_ref_kb[2]   = { 0x01, 0x01 };
static const uint8_t rep_ref_ms[2]   = { 0x02, 0x01 };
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
        uint16_t rlen = (attr_handle == kbInputHandle) ? 8 : ((attr_handle == mouseInputHandle) ? 4 : 2);
        return os_mbuf_append(ctxt->om, zero, rlen) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    }
    return 0;
}

static int gatt_dsc_access(uint16_t conn_handle, uint16_t attr_handle,
                           struct ble_gatt_access_ctxt *ctxt, void *arg) {
    const uint8_t *ref = (const uint8_t *)arg;
    return os_mbuf_append(ctxt->om, ref, 2) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
}

static const uint8_t pnp_id_val[7]  = { 0x02, 0xE5, 0x02, 0xCD, 0xAB, 0x01, 0x00 };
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
};
static void sendMergedKeyboardBle(void) {
    xSemaphoreTake(bleTxLock, portMAX_DELAY);
    if (bleConnected && kbNotifyEnabled && bleConnHandle != BLE_HS_CONN_HANDLE_NONE) {
        uint8_t rep[8] = {0};
        rep[0] = usbMod | padMod | mouseMod;
        int idx = 2;
        for (int i = 0; i < 6 && idx < 8; i++) {
            if (usbKeys[i] != 0) rep[idx++] = usbKeys[i];
        }
        for (int i = 0; i < 6 && idx < 8; i++) {
            if (padKeys[i] != 0) rep[idx++] = padKeys[i];
        }
        if (mouseKey != 0 && idx < 8) rep[idx++] = mouseKey;
        if (memcmp(rep, lastSentKbReport, 8) != 0) {
            struct os_mbuf *om = ble_hs_mbuf_from_flat(rep, 8);
            if (om && ble_gatts_notify_custom(bleConnHandle, kbInputHandle, om) == 0) {
                memcpy(lastSentKbReport, rep, 8);
            }
        }
    }
    xSemaphoreGive(bleTxLock);
}

static bool sendMouseBle(uint8_t buttons, int8_t dx, int8_t dy, int8_t wheel) {
    if (!bleConnected || !mouseNotifyEnabled || bleConnHandle == BLE_HS_CONN_HANDLE_NONE) return false;
    uint8_t rep[4] = { buttons & 0x07, (uint8_t)dx, (uint8_t)dy, (uint8_t)wheel };
    struct os_mbuf *om = ble_hs_mbuf_from_flat(rep, 4);
    return om != NULL && ble_gatts_notify_custom(bleConnHandle, mouseInputHandle, om) == 0;
}

// Ask for a 7.5-15 ms connection interval. Done after encryption so it
// cannot collide with the reconnect handshake.
static void requestFastInterval(uint16_t conn_handle) {
    struct ble_gap_upd_params params = {
        .itvl_min = 6, .itvl_max = 12, .latency = 0, .supervision_timeout = 400
    };
    int rc = ble_gap_update_params(conn_handle, &params);
    if (rc != 0) ESP_LOGW(TAG, "Interval request failed: %d", rc);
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
            memset(lastSentKbReport, 0, sizeof(lastSentKbReport));
            statusDirty = true;
            bleConnHandle = BLE_HS_CONN_HANDLE_NONE;
            ble_start_adv();
            break;
        case BLE_GAP_EVENT_SUBSCRIBE:
            if (event->subscribe.attr_handle == kbInputHandle) kbNotifyEnabled = event->subscribe.cur_notify;
            if (event->subscribe.attr_handle == mouseInputHandle) mouseNotifyEnabled = event->subscribe.cur_notify;
            break;
        case BLE_GAP_EVENT_ENC_CHANGE:
            ESP_LOGI(TAG, "Encryption change, status=%d", event->enc_change.status);
            if (event->enc_change.status == 0) requestFastInterval(event->enc_change.conn_handle);
            break;
        case BLE_GAP_EVENT_CONN_UPDATE: {
            struct ble_gap_conn_desc d;
            if (ble_gap_conn_find(event->conn_update.conn_handle, &d) == 0) {
                ESP_LOGI(TAG, "Connection interval: %d x 1.25 ms", d.conn_itvl);
            }
            break;
        }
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
    ble_start_adv();
}

static void nimble_host_task(void *param) {
    nimble_port_run();
    nimble_port_freertos_deinit();
}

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
        if (keycode[i] > 3 && keycode[i] != 0x47) usbKeys[out++] = keycode[i];
    }
    sendMergedKeyboardBle();
}

// --- Mouse report layout, read from the mouse's own HID report descriptor ---
typedef struct { uint16_t off; uint8_t size; } hid_field_t;
typedef struct {
    bool valid;
    uint8_t report_id;              // 0 = reports carry no ID byte
    hid_field_t btn, x, y, wheel;   // bit offsets, counted after the ID byte
} mouse_layout_t;

static bool parseMouseLayout(const uint8_t *d, size_t n, mouse_layout_t *m) {
    uint16_t page = 0, usages[16], usageMin = 0;
    uint8_t rsize = 0, rcount = 0, rid = 0, nUsages = 0;
    uint16_t bitPos = 0;
    mouse_layout_t cur = {0};

    for (size_t i = 0; i < n; ) {
        uint8_t prefix = d[i++];
        if (prefix == 0xFE) {                       // long item: skip
            if (i >= n) break;
            i += 2 + d[i];
            continue;
        }
        uint8_t len = prefix & 0x03;
        if (len == 3) len = 4;
        if (i + len > n) break;
        uint32_t val = 0;
        for (uint8_t b = 0; b < len; b++) val |= (uint32_t)d[i + b] << (8 * b);
        i += len;

        switch (prefix & 0xFC) {
            case 0x04: page = val; break;           // Usage Page
            case 0x74: rsize = val; break;          // Report Size
            case 0x94: rcount = val; break;         // Report Count
            case 0x84:                              // Report ID: start of another report
                if (cur.x.size && cur.y.size) { cur.valid = true; *m = cur; return true; }
                rid = val; bitPos = 0; memset(&cur, 0, sizeof(cur));
                break;
            case 0x08: if (nUsages < 16) usages[nUsages++] = val; break;   // Usage
            case 0x18: usageMin = val; break;       // Usage Minimum
            case 0x80:                              // Input
                if (!(val & 0x01)) {                // data, not padding
                    cur.report_id = rid;
                    if (page == 0x09 && usageMin == 1 && rsize == 1) {
                        cur.btn.off = bitPos;
                        cur.btn.size = rcount > 8 ? 8 : rcount;
                    }
                    for (int f = 0; page == 0x01 && f < rcount && nUsages; f++) {
                        uint16_t u = usages[f < nUsages ? f : nUsages - 1];
                        hid_field_t fld = { (uint16_t)(bitPos + f * rsize), rsize };
                        if (u == 0x30) cur.x = fld;
                        if (u == 0x31) cur.y = fld;
                        if (u == 0x38) cur.wheel = fld;
                    }
                }
                bitPos += rsize * rcount;
                nUsages = 0; usageMin = 0;
                break;
            case 0x90: case 0xB0: case 0xA0: case 0xC0:   // other main items
                nUsages = 0; usageMin = 0;
                break;
            default: break;
        }
    }
    if (cur.x.size && cur.y.size) { cur.valid = true; *m = cur; return true; }
    return false;
}

static int32_t hidBits(const uint8_t *p, size_t len, hid_field_t f, bool isSigned) {
    if (f.size == 0 || f.size > 16 || (size_t)(f.off + f.size + 7) / 8 > len) return 0;
    uint32_t v = 0;
    for (int b = 0; b < f.size; b++) {
        int bit = f.off + b;
        v |= (uint32_t)((p[bit / 8] >> (bit % 8)) & 1) << b;
    }
    if (isSigned && (v & (1UL << (f.size - 1)))) v |= ~((1UL << f.size) - 1);
    return (int32_t)v;
}

static mouse_layout_t mouseLayout = {0};

static int pendDx = 0, pendDy = 0, pendWheel = 0;
static uint8_t mouseButtons = 0;

static int8_t clamp8(int v) {
    return (int8_t)(v > 127 ? 127 : (v < -127 ? -127 : v));
}

// Sends pending movement; anything the BLE queue refuses is retried later
static void flushMouse(void) {
    xSemaphoreTake(bleTxLock, portMAX_DELAY);
    if (!bleConnected || !mouseNotifyEnabled) {
        pendDx = pendDy = pendWheel = 0;
    }
    for (int n = 0; n < 4; n++) {
        if (pendDx == 0 && pendDy == 0 && pendWheel == 0 && mouseButtons == prevMouseButtons) break;
        int8_t sx = clamp8(pendDx), sy = clamp8(pendDy), sw = clamp8(pendWheel);
        uint8_t b = mouseButtons;
        if (!sendMouseBle(b, sx, sy, sw)) break;
        pendDx -= sx;
        pendDy -= sy;
        pendWheel -= sw;
        prevMouseButtons = b;
    }
    xSemaphoreGive(bleTxLock);
}

static void processUsbMouse(uint8_t buttons, int dx, int dy, int8_t wheel) {
    usbActive = true;

    bool middle = (buttons & 0x04) != 0;
    if (middle != (mouseKey != 0)) {
        mouseMod = middle ? 0x08 : 0;   // Left GUI
        mouseKey = middle ? 0x28 : 0;   // Enter
        sendMergedKeyboardBle();
    }
    xSemaphoreTake(bleTxLock, portMAX_DELAY);
    mouseButtons = buttons & 0x03;   // only left and right go out as mouse buttons
    pendDx += dx;
    pendDy += dy;
    pendWheel += wheel;
    xSemaphoreGive(bleTxLock);
    flushMouse();
}

static void handleMouseReport(const uint8_t *data, size_t len) {
    if (mouseLayout.valid) {
        if (mouseLayout.report_id != 0) {
            if (len < 2 || data[0] != mouseLayout.report_id) return;
            data++; len--;
        }
        processUsbMouse((uint8_t)hidBits(data, len, mouseLayout.btn, false),
                        hidBits(data, len, mouseLayout.x, true),
                        hidBits(data, len, mouseLayout.y, true),
                        (int8_t)hidBits(data, len, mouseLayout.wheel, true));
    } else if (len >= 5) {
        // Fallback: 12-bit X/Y packed in data[1..3]
        int dx = data[1] | ((data[2] & 0x0F) << 8);
        int dy = (data[2] >> 4) | (data[3] << 4);
        if (dx & 0x800) dx -= 0x1000;
        if (dy & 0x800) dy -= 0x1000;
        processUsbMouse(data[0], dx, dy, (int8_t)data[4]);
    } else if (len == 4) {
        processUsbMouse(data[0], (int8_t)data[1], (int8_t)data[2], (int8_t)data[3]);
    } else if (len == 3) {
        processUsbMouse(data[0], (int8_t)data[1], (int8_t)data[2], 0);
    }
}

static void hid_host_interface_callback(hid_host_device_handle_t hid_device_handle,
                                        const hid_host_interface_event_t event, void *arg) {
    uint8_t data[64] = {0};
    size_t len = 0;
    hid_host_dev_params_t params;
    if (hid_host_device_get_params(hid_device_handle, &params) != ESP_OK) return;

    if (event == HID_HOST_INTERFACE_EVENT_INPUT_REPORT) {
        if (hid_host_device_get_raw_input_report_data(hid_device_handle, data, sizeof(data), &len) != ESP_OK) return;
        if (params.proto == HID_PROTOCOL_KEYBOARD) {
            if (len >= 8) processUsbKeyboard(data[0], &data[2]);
        } else if (params.proto == HID_PROTOCOL_MOUSE) {
            static int rawLogged = 0;   // first few raw reports, for troubleshooting
            if (rawLogged < 10) { rawLogged++; ESP_LOG_BUFFER_HEX(TAG, data, len); }
            handleMouseReport(data, len);
        }
    } else if (event == HID_HOST_INTERFACE_EVENT_DISCONNECTED) {
        ESP_LOGI(TAG, "HID device removed (proto %d)", params.proto);
        if (hid_device_handle == kb_dev_handle) {
            kb_dev_handle = NULL;
            usbMod = 0;
            memset(usbKeys, 0, sizeof(usbKeys));
            memset(prevKeys, 0, sizeof(prevKeys));
            sendMergedKeyboardBle();
        }
        if (hid_device_handle == mouse_dev_handle) {
            mouse_dev_handle = NULL;
            processUsbMouse(0, 0, 0, 0);
        }
        usbActive = (kb_dev_handle != NULL) || (mouse_dev_handle != NULL);
        statusDirty = true;
        hid_host_device_close(hid_device_handle);
    }
}

// Runs in the HID driver task. Control requests would block that task,
// so only hand the device over to app_main.
static void hid_host_device_event(hid_host_device_handle_t hid_device_handle,
                                  const hid_host_driver_event_t event, void *arg) {
    if (event == HID_HOST_DRIVER_EVENT_CONNECTED) {
        xQueueSend(hidDevQueue, &hid_device_handle, 0);
    }
}

static void openHidDevice(hid_host_device_handle_t dev) {
    hid_host_dev_params_t params;
    if (hid_host_device_get_params(dev, &params) != ESP_OK) return;
    ESP_LOGI(TAG, "HID interface: addr=%d iface=%d subclass=%d proto=%d",
             params.addr, params.iface_num, params.sub_class, params.proto);

    // Skip extra interfaces (media keys etc.) to save USB host channels
    if (params.proto != HID_PROTOCOL_KEYBOARD && params.proto != HID_PROTOCOL_MOUSE) return;

    const hid_host_device_config_t cfg = { .callback = hid_host_interface_callback, .callback_arg = NULL };
    esp_err_t err = hid_host_device_open(dev, &cfg);
    if (err != ESP_OK) {
        ESP_LOGE(TAG, "open failed: %s", esp_err_to_name(err));
        return;
    }
    if (params.proto == HID_PROTOCOL_KEYBOARD && params.sub_class == HID_SUBCLASS_BOOT_INTERFACE) {
        err = hid_class_request_set_protocol(dev, HID_REPORT_PROTOCOL_BOOT);
        if (err != ESP_OK) ESP_LOGW(TAG, "set_protocol: %s", esp_err_to_name(err));
        hid_class_request_set_idle(dev, 0, 0); // some keyboards reject this
    }
    if (params.proto == HID_PROTOCOL_MOUSE) {
        size_t descLen = 0;
        const uint8_t *desc = hid_host_get_report_descriptor(dev, &descLen);
        memset(&mouseLayout, 0, sizeof(mouseLayout));
        if (desc != NULL && parseMouseLayout(desc, descLen, &mouseLayout)) {
            ESP_LOGI(TAG, "Mouse layout: id=%d btn@%d x@%d/%d y@%d/%d wheel@%d",
                     mouseLayout.report_id, mouseLayout.btn.off, mouseLayout.x.off, mouseLayout.x.size,
                     mouseLayout.y.off, mouseLayout.y.size, mouseLayout.wheel.off);
        } else {
            ESP_LOGW(TAG, "Mouse layout not parsed, using fallback");
        }
    }
    err = hid_host_device_start(dev);
    if (err != ESP_OK) {
        ESP_LOGE(TAG, "start failed: %s", esp_err_to_name(err));
        hid_host_device_close(dev);
        return;
    }
    if (params.proto == HID_PROTOCOL_KEYBOARD) {
        kb_dev_handle = dev;
        ledUpdatePending = true;
    } else {
        mouse_dev_handle = dev;
    }
    usbActive = true;
    statusDirty = true;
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
    /* The "nvs" partition is shared with the other firmwares (Boot Menu pairing, MediaBox settings):
     * never erase it, even when it reports an error. */
    esp_err_t ret = nvs_flash_init();
    if (ret != ESP_OK) {
        ESP_LOGW(TAG, "shared NVS not usable (%s): continuing without erasing it", esp_err_to_name(ret));
    }

    uint8_t bleMac[6] = {0x02, 0x1A, 0x2B, 0x3C, 0x4D, 0x5E};
    esp_iface_mac_addr_set(bleMac, ESP_MAC_BT);

    bleTxLock = xSemaphoreCreateMutex();
    hidDevQueue = xQueueCreate(8, sizeof(hid_host_device_handle_t));

    lcd_init();

    ESP_ERROR_CHECK(nimble_port_init());
    ble_hs_cfg.sync_cb = ble_on_sync;
    ble_hs_cfg.sm_io_cap = BLE_SM_IO_CAP_NO_IO;
    ble_hs_cfg.sm_bonding = 1;
    ble_hs_cfg.sm_mitm = 0;
    ble_hs_cfg.sm_sc = 1;
    ble_hs_cfg.sm_our_key_dist = BLE_SM_PAIR_KEY_DIST_ENC | BLE_SM_PAIR_KEY_DIST_ID;
    ble_hs_cfg.sm_their_key_dist = BLE_SM_PAIR_KEY_DIST_ENC | BLE_SM_PAIR_KEY_DIST_ID;
    ble_hs_cfg.store_status_cb = ble_store_util_status_rr;
    ble_store_config_init();
    ble_svc_gap_init();
    ble_svc_gatt_init();
    ble_gatts_count_cfg(gatt_svcs);
    ble_gatts_add_svcs(gatt_svcs);
    ble_svc_gap_device_name_set("ESP32 USB Hub BLE");
    nimble_port_freertos_init(nimble_host_task);

    const usb_host_config_t host_cfg = { .skip_phy_setup = false, .intr_flags = ESP_INTR_FLAG_LEVEL1 };
    ESP_ERROR_CHECK(usb_host_install(&host_cfg));
    xTaskCreatePinnedToCore(usb_lib_task, "usb_lib", 4096, NULL, 2, NULL, 0);
    const hid_host_driver_config_t hid_cfg = {
        .create_background_task = true, .task_priority = 5,
        .stack_size = 4096, .core_id = 0, .callback = hid_host_device_event, .callback_arg = NULL
    };
    ESP_ERROR_CHECK(hid_host_install(&hid_cfg));

    pollController();
    drawStatusScreen(false);

    while (1) {
        if (menuReturnRequested) { menuReturnRequested = false; returnToBootMenu(); }
        if (screenToggleRequested) { screenToggleRequested = false; toggleScreenManual(); }
        hid_host_device_handle_t newDev;
        while (xQueueReceive(hidDevQueue, &newDev, 0) == pdTRUE) openHidDevice(newDev);
        sendMergedKeyboardBle(); // no-op unless a report changed or a send failed
        flushMouse();            // no-op unless movement is still waiting
        if (statusDirty || bleConnected != lastBleConn || usbActive != lastUsbActive) {
            statusDirty = false;
            manualWake = false;
            drawStatusScreen(false);
        }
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
