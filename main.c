#define _GNU_SOURCE

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/poll.h>
#include <time.h>
#include <unistd.h>

#include <wayland-client-protocol.h>
#include <wayland-client.h>

#include "viewporter.h"
#include "wlr-layer-shell-unstable-v1.h"
#include "wlr-virtual-pointer-unstable-v1.h"

static volatile sig_atomic_t running = 1;

static struct wl_display *display = NULL;
static struct wl_registry *registry = NULL;
static struct wl_compositor *compositor = NULL;
static struct wl_shm *shm = NULL;
static struct wl_seat *seat = NULL;
static struct wl_pointer *pointer = NULL;
static struct zwlr_layer_shell_v1 *layer_shell = NULL;
static struct wp_viewporter *viewporter = NULL;
static struct zwlr_virtual_pointer_manager_v1 *virtual_pointer_manager = NULL;
static struct zwlr_virtual_pointer_v1 *virtual_pointer = NULL;

struct output_state {
  uint32_t registry_id;
  struct wl_output *output;
  struct wl_surface *surface;
  struct zwlr_layer_surface_v1 *layer_surface;
  struct wp_viewport *viewport;
  struct wl_buffer *buffer;
  uint32_t *pixels;
  size_t shm_pool_size;
  int32_t x;
  int32_t y;
  int width;
  int height;
  struct output_state *next;
};

static struct output_state *outputs = NULL;
static struct output_state *active_output = NULL;
static int cursor_x = 0;
static int cursor_y = 0;
static int signal_pipe[2] = {-1, -1};

static void handle_signal(int signum) {
  (void)signum;
  running = 0;

  if (signal_pipe[1] >= 0) {
    const uint8_t byte = 1;
    ssize_t unused = write(signal_pipe[1], &byte, sizeof(byte));
    (void)unused;
  }
}

static struct output_state *find_output_by_surface(struct wl_surface *surface) {
  for (struct output_state *state = outputs; state != NULL;
       state = state->next) {
    if (state->surface == surface) {
      return state;
    }
  }
  return NULL;
}

static void randname(char *buf) {
  struct timespec ts;
  clock_gettime(CLOCK_REALTIME, &ts);
  long r = ts.tv_nsec;

  for (int i = 0; i < 6; ++i) {
    buf[i] = 'A' + (r & 15) + (r & 16) * 2;
    r >>= 5;
  }
}

static int create_shm_file(void) {
  int retries = 100;

  do {
    char name[] = "/wl_shm-XXXXXX";
    randname(name + sizeof(name) - 7);
    retries--;

    int fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL, 0600);
    if (fd >= 0) {
      shm_unlink(name);
      return fd;
    }
  } while (retries > 0 && errno == EEXIST);

  return -1;
}

static int allocate_shm_file(size_t size) {
  int fd = create_shm_file();
  if (fd < 0) {
    return -1;
  }

  int ret;
  do {
    ret = ftruncate(fd, size);
  } while (ret < 0 && errno == EINTR);

  if (ret < 0) {
    close(fd);
    return -1;
  }

  return fd;
}

static bool allocate_output_buffer(struct output_state *state) {
  const int stride = state->width * 4;
  int fd;

  state->shm_pool_size = (size_t)state->height * stride;
  fd = allocate_shm_file(state->shm_pool_size);
  if (fd < 0) {
    return false;
  }

  state->pixels = mmap(NULL, state->shm_pool_size, PROT_READ | PROT_WRITE,
                       MAP_SHARED, fd, 0);
  if (state->pixels == MAP_FAILED) {
    state->pixels = NULL;
    close(fd);
    return false;
  }

  memset(state->pixels, 0, state->shm_pool_size);

  struct wl_shm_pool *pool = wl_shm_create_pool(shm, fd, state->shm_pool_size);
  state->buffer = wl_shm_pool_create_buffer(
      pool, 0, state->width, state->height, stride, WL_SHM_FORMAT_ARGB8888);

  wl_shm_pool_destroy(pool);
  close(fd);

  return state->buffer != NULL;
}

static void destroy_output_state(struct output_state *state) {
  if (state == NULL) {
    return;
  }

  if (active_output == state) {
    active_output = NULL;
  }

  if (state->viewport != NULL) {
    wp_viewport_destroy(state->viewport);
  }
  if (state->buffer != NULL) {
    wl_buffer_destroy(state->buffer);
  }
  if (state->pixels != NULL) {
    munmap(state->pixels, state->shm_pool_size);
  }
  if (state->layer_surface != NULL) {
    zwlr_layer_surface_v1_destroy(state->layer_surface);
  }
  if (state->surface != NULL) {
    wl_surface_destroy(state->surface);
  }
  if (state->output != NULL) {
    wl_output_destroy(state->output);
  }

  free(state);
}

static void draw_ruler(void) {
  const int arm = 600;
  const int line_width = 2;
  const uint32_t ruler_color = 0xff228800;

  for (struct output_state *state = outputs; state != NULL;
       state = state->next) {
    if (state->pixels == NULL || state->buffer == NULL ||
        state->surface == NULL) {
      continue;
    }

    memset(state->pixels, 0, state->shm_pool_size);

    int local_y = cursor_y - state->y;

    if (local_y >= 0 && local_y < state->height) {
      for (int dy = 0; dy < line_width; dy++) {
        int y = local_y + dy;
        if (y >= 0 && y < state->height) {
          int min_x = cursor_x - state->x - arm;
          int max_x = cursor_x - state->x + arm;

          if (min_x < 0) {
            min_x = 0;
          }
          if (max_x >= state->width) {
            max_x = state->width - 1;
          }

          for (int x = min_x; x <= max_x; x++) {
            state->pixels[y * state->width + x] = ruler_color;
          }
        }
      }
    }

    wl_surface_attach(state->surface, state->buffer, 0, 0);
    wl_surface_damage(state->surface, 0, 0, INT32_MAX, INT32_MAX);
    wl_surface_commit(state->surface);
  }
}

static void clear_ruler(void) {
  for (struct output_state *state = outputs; state != NULL;
       state = state->next) {
    if (state->pixels == NULL || state->buffer == NULL ||
        state->surface == NULL) {
      continue;
    }

    memset(state->pixels, 0, state->shm_pool_size);

    wl_surface_attach(state->surface, state->buffer, 0, 0);
    wl_surface_damage(state->surface, 0, 0, INT32_MAX, INT32_MAX);
    wl_surface_commit(state->surface);
  }
}

static void pointer_handle_enter(void *data, struct wl_pointer *wl_pointer,
                                 uint32_t serial, struct wl_surface *surface,
                                 wl_fixed_t surface_x, wl_fixed_t surface_y) {
  (void)data;
  (void)wl_pointer;
  (void)serial;

  struct output_state *state = find_output_by_surface(surface);
  int local_x = wl_fixed_to_int(surface_x);
  int local_y = wl_fixed_to_int(surface_y);

  if (state == NULL) {
    cursor_x = local_x;
    cursor_y = local_y;
  } else {
    active_output = state;
    cursor_x = state->x + local_x;
    cursor_y = state->y + local_y;
  }

  draw_ruler();
}

static void pointer_handle_leave(void *data, struct wl_pointer *wl_pointer,
                                 uint32_t serial, struct wl_surface *surface) {
  (void)data;
  (void)wl_pointer;
  (void)serial;

  if (active_output != NULL && active_output->surface == surface) {
    active_output = NULL;
  }
}

static void pointer_handle_motion(void *data, struct wl_pointer *wl_pointer,
                                  uint32_t time, wl_fixed_t surface_x,
                                  wl_fixed_t surface_y) {
  (void)data;
  (void)wl_pointer;
  (void)time;

  if (active_output == NULL) {
    return;
  }

  cursor_x = active_output->x + wl_fixed_to_int(surface_x);
  cursor_y = active_output->y + wl_fixed_to_int(surface_y);

  // printf("%d %d\n", cursor_x, cursor_y);
  // fflush(stdout);
  draw_ruler();
}

static void pointer_handle_button(void *data, struct wl_pointer *wl_pointer,
                                  uint32_t serial, uint32_t time,
                                  uint32_t button, uint32_t state) {
  (void)data;
  (void)wl_pointer;
  (void)serial;
  (void)time;
  (void)button;
  (void)state;
}

static void pointer_handle_axis(void *data, struct wl_pointer *wl_pointer,
                                uint32_t time, uint32_t axis,
                                wl_fixed_t value) {
  (void)data;
  (void)wl_pointer;
  (void)time;
  (void)axis;
  (void)value;
}

static const struct wl_pointer_listener pointer_listener = {
    .enter = pointer_handle_enter,
    .leave = pointer_handle_leave,
    .motion = pointer_handle_motion,
    .button = pointer_handle_button,
    .axis = pointer_handle_axis,
};

static void seat_handle_capabilities(void *data, struct wl_seat *wl_seat,
                                     uint32_t caps) {
  (void)data;
  (void)wl_seat;

  if ((caps & WL_SEAT_CAPABILITY_POINTER) && pointer == NULL) {
    pointer = wl_seat_get_pointer(seat);
    wl_pointer_add_listener(pointer, &pointer_listener, NULL);
  }

  if (virtual_pointer_manager != NULL && virtual_pointer == NULL) {
    virtual_pointer = zwlr_virtual_pointer_manager_v1_create_virtual_pointer(
        virtual_pointer_manager, seat);
  }
}

static const struct wl_seat_listener seat_listener = {
    .capabilities = seat_handle_capabilities,
};

static void output_handle_geometry(void *data, struct wl_output *wl_output,
                                   int32_t x, int32_t y, int32_t physical_width,
                                   int32_t physical_height, int32_t subpixel,
                                   const char *make, const char *model,
                                   int32_t transform) {
  (void)wl_output;
  (void)physical_width;
  (void)physical_height;
  (void)subpixel;
  (void)make;
  (void)model;
  (void)transform;

  struct output_state *state = data;
  state->x = x;
  state->y = y;
}

static void output_handle_mode(void *data, struct wl_output *wl_output,
                               uint32_t flags, int32_t width, int32_t height,
                               int32_t refresh) {
  (void)data;
  (void)wl_output;
  (void)flags;
  (void)width;
  (void)height;
  (void)refresh;
}

static void output_handle_done(void *data, struct wl_output *wl_output) {
  (void)data;
  (void)wl_output;
}

static void output_handle_scale(void *data, struct wl_output *wl_output,
                                int32_t factor) {
  (void)data;
  (void)wl_output;
  (void)factor;
}

static const struct wl_output_listener output_listener = {
    .geometry = output_handle_geometry,
    .mode = output_handle_mode,
    .done = output_handle_done,
    .scale = output_handle_scale,
};

static void global_registry_handler(void *data, struct wl_registry *wl_registry,
                                    uint32_t id, const char *interface,
                                    uint32_t version) {
  (void)data;
  (void)version;

  if (strcmp(interface, wl_shm_interface.name) == 0) {
    shm = wl_registry_bind(wl_registry, id, &wl_shm_interface, 1);
  } else if (strcmp(interface, wl_compositor_interface.name) == 0) {
    compositor = wl_registry_bind(wl_registry, id, &wl_compositor_interface, 4);
  } else if (strcmp(interface, zwlr_layer_shell_v1_interface.name) == 0) {
    layer_shell =
        wl_registry_bind(wl_registry, id, &zwlr_layer_shell_v1_interface, 2);
  } else if (strcmp(interface, wp_viewporter_interface.name) == 0) {
    viewporter = wl_registry_bind(wl_registry, id, &wp_viewporter_interface, 1);
  } else if (strcmp(interface,
                    zwlr_virtual_pointer_manager_v1_interface.name) == 0) {
    virtual_pointer_manager = wl_registry_bind(
        wl_registry, id, &zwlr_virtual_pointer_manager_v1_interface, 2);
  } else if (strcmp(interface, wl_seat_interface.name) == 0) {
    seat = wl_registry_bind(wl_registry, id, &wl_seat_interface, 1);
    wl_seat_add_listener(seat, &seat_listener, NULL);
  } else if (strcmp(interface, wl_output_interface.name) == 0) {
    struct output_state *state = calloc(1, sizeof(*state));
    if (state == NULL) {
      fprintf(stderr, "out of memory\n");
      exit(1);
    }

    state->registry_id = id;
    state->output = wl_registry_bind(wl_registry, id, &wl_output_interface, 2);
    wl_output_add_listener(state->output, &output_listener, state);
    state->next = outputs;
    outputs = state;
  }
}

static void global_registry_remove_handler(void *data,
                                           struct wl_registry *wl_registry,
                                           uint32_t id) {
  (void)data;
  (void)wl_registry;

  struct output_state **current = &outputs;
  while (*current != NULL) {
    if ((*current)->registry_id == id) {
      struct output_state *state = *current;
      *current = state->next;
      destroy_output_state(state);
      return;
    }
    current = &(*current)->next;
  }
}

static const struct wl_registry_listener registry_listener = {
    .global = global_registry_handler,
    .global_remove = global_registry_remove_handler,
};

static void layer_surface_handle_configure(
    void *data, struct zwlr_layer_surface_v1 *layer_surface, uint32_t serial,
    uint32_t width, uint32_t height) {
  struct output_state *state = data;

  state->width = width;
  state->height = height;
  zwlr_layer_surface_v1_ack_configure(layer_surface, serial);

  if (state->buffer == NULL && !allocate_output_buffer(state)) {
    running = 0;
    return;
  }

  wl_surface_attach(state->surface, state->buffer, 0, 0);
  wp_viewport_set_destination(state->viewport, state->width, state->height);
  wl_surface_damage(state->surface, 0, 0, INT32_MAX, INT32_MAX);
  wl_surface_commit(state->surface);
}

static void
layer_surface_handle_closed(void *data,
                            struct zwlr_layer_surface_v1 *layer_surface) {
  (void)layer_surface;

  struct output_state *state = data;
  if (active_output == state) {
    active_output = NULL;
  }
}

static const struct zwlr_layer_surface_v1_listener layer_surface_listener = {
    .configure = layer_surface_handle_configure,
    .closed = layer_surface_handle_closed,
};

static void create_output_overlays(void) {
  for (struct output_state *state = outputs; state != NULL;
       state = state->next) {
    state->surface = wl_compositor_create_surface(compositor);
    if (state->surface == NULL) {
      fprintf(stderr, "failed to create surface\n");
      exit(1);
    }

    state->layer_surface = zwlr_layer_shell_v1_get_layer_surface(
        layer_shell, state->surface, state->output,
        ZWLR_LAYER_SHELL_V1_LAYER_OVERLAY, "ruler");
    zwlr_layer_surface_v1_add_listener(state->layer_surface,
                                       &layer_surface_listener, state);

    state->viewport = wp_viewporter_get_viewport(viewporter, state->surface);
    zwlr_layer_surface_v1_set_anchor(state->layer_surface,
                                     ZWLR_LAYER_SURFACE_V1_ANCHOR_TOP |
                                         ZWLR_LAYER_SURFACE_V1_ANCHOR_LEFT |
                                         ZWLR_LAYER_SURFACE_V1_ANCHOR_RIGHT |
                                         ZWLR_LAYER_SURFACE_V1_ANCHOR_BOTTOM);
    zwlr_layer_surface_v1_set_keyboard_interactivity(state->layer_surface,
                                                     false);
    zwlr_layer_surface_v1_set_exclusive_zone(state->layer_surface, -1);
    wl_surface_commit(state->surface);
  }
}

static void trigger_pointer_probe(void) {
  if (virtual_pointer != NULL) {
    zwlr_virtual_pointer_v1_motion(virtual_pointer, 0, 0, 0);
    zwlr_virtual_pointer_v1_frame(virtual_pointer);
  }
}

int main(void) {
  display = wl_display_connect(NULL);
  if (display == NULL) {
    return 1;
  }

  if (pipe2(signal_pipe, O_NONBLOCK | O_CLOEXEC) < 0) {
    perror("pipe");
    wl_display_disconnect(display);
    return 1;
  }

  struct sigaction sa = {0};
  sa.sa_handler = handle_signal;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGINT, &sa, NULL);
  sigaction(SIGTERM, &sa, NULL);

  registry = wl_display_get_registry(display);
  wl_registry_add_listener(registry, &registry_listener, NULL);
  wl_display_roundtrip(display);

  struct {
    const char *name;
    bool found;
  } required_globals[] = {
      {"wl_compositor", compositor != NULL},
      {"wl_shm", shm != NULL},
      {"zwlr_layer_shell_v1", layer_shell != NULL},
      {"wp_viewporter", viewporter != NULL},
      {"zwlr_virtual_pointer_manager_v1", virtual_pointer_manager != NULL},
  };

  for (size_t i = 0; i < sizeof(required_globals) / sizeof(required_globals[0]);
       i++) {
    if (required_globals[i].found) {
      continue;
    }

    if (strcmp(required_globals[i].name, "zwlr_virtual_pointer_manager_v1") ==
        0) {
      fprintf(
          stderr,
          "The compositor lacks zwlr_virtual_pointer_manager_v1 support.\n");
      return 1;
    }

    fprintf(stderr, "The compositor lacks %s support.\n",
            required_globals[i].name);
    return 1;
  }

  if (outputs == NULL) {
    fprintf(stderr, "No wl_output globals found.\n");
    return 1;
  }

  create_output_overlays();
  wl_display_roundtrip(display);
  trigger_pointer_probe();

  int display_fd = wl_display_get_fd(display);
  while (running) {
    if (wl_display_flush(display) < 0 && errno != EAGAIN) {
      break;
    }

    struct pollfd fds[] = {
        {.fd = display_fd, .events = POLLIN},
        {.fd = signal_pipe[0], .events = POLLIN},
    };

    int poll_ret;
    do {
      poll_ret = poll(fds, 2, -1);
    } while (poll_ret < 0 && errno == EINTR);

    if (poll_ret < 0) {
      break;
    }

    if ((fds[1].revents & POLLIN) != 0) {
      uint8_t byte;
      read(signal_pipe[0], &byte, sizeof(byte));
      break;
    }

    if ((fds[0].revents & (POLLIN | POLLERR | POLLHUP)) != 0) {
      if (wl_display_dispatch(display) < 0) {
        break;
      }
    } else if (wl_display_dispatch_pending(display) < 0) {
      break;
    }
  }

  clear_ruler();
  wl_display_roundtrip(display);

  while (outputs != NULL) {
    struct output_state *state = outputs;
    outputs = state->next;
    destroy_output_state(state);
  }

  if (pointer != NULL) {
    wl_pointer_destroy(pointer);
  }
  if (virtual_pointer != NULL) {
    zwlr_virtual_pointer_v1_destroy(virtual_pointer);
  }
  if (seat != NULL) {
    wl_seat_destroy(seat);
  }
  if (viewporter != NULL) {
    wp_viewporter_destroy(viewporter);
  }
  if (layer_shell != NULL) {
    zwlr_layer_shell_v1_destroy(layer_shell);
  }
  if (compositor != NULL) {
    wl_compositor_destroy(compositor);
  }
  if (registry != NULL) {
    wl_registry_destroy(registry);
  }
  if (display != NULL) {
    wl_display_disconnect(display);
  }
  if (signal_pipe[0] >= 0) {
    close(signal_pipe[0]);
  }
  if (signal_pipe[1] >= 0) {
    close(signal_pipe[1]);
  }

  return 0;
}
