#base main screen for editing
from idlelib.macosx import preferTabsPreferenceWarning
import copy
from multiprocessing.connection import reduce_connection
from collections import deque
from pathlib import Path
import pygame
import heapq

import main
from board import boards

import math



BASE_DIR = Path(__file__).resolve().parent

pygame.init()  #this code initializes any imported library submodules
# width = 660 #screen width
# height = 722 #screen height

width = 660
height = 776
tile_size = 22
half_tile = 11
game_over = False
victory = False
color = 'blue'
PI = math.pi

#***************************LOADING PACMAN IMAGES *******************************
pacman_Images = []
for i  in range(1, 5):
    img_path = BASE_DIR /"Pacman" / f"Pac{i}.png"
    pacman_Images.append(pygame.transform.scale(pygame.image.load(img_path),(30,30))) #loads and scales the images to size

#******************************LOADING GHOST IMAGES ****************************
img_path2 = BASE_DIR /"Ghost_img"
blinky_img = pygame.transform.scale(pygame.image.load(img_path2/'red.png'),(30,30))
pinky_img = pygame.transform.scale(pygame.image.load(img_path2/"pink.png"),(30,30))
inky_img = pygame.transform.scale(pygame.image.load(img_path2/"blue.png"),(30,30))
clyde_img = pygame.transform.scale(pygame.image.load(img_path2/"orange.png"),(30,30))
spooked_img = pygame.transform.scale(pygame.image.load(img_path2/"powerup.png"),(30,30))
dead_img = pygame.transform.scale(pygame.image.load(img_path2/"dead.png"),(30,30))

#********************loading sounds ******************
aud_path = BASE_DIR /'sounds'
hit = pygame.mixer.Sound(aud_path/'waka.wav')
boost = pygame.mixer.Sound(aud_path/'power_dot.wav')
eat_ghost = pygame.mixer.Sound(aud_path /'eat_ghost.wav')
game_lose = pygame.mixer.Sound(aud_path/'gameOver.wav')
game_win = pygame.mixer.Sound(aud_path/'gameWin.wav')

#******************* variable definitions *******************************
pacman_x = 330  # Pac-man's starting position
pacman_y = 655

# grid_x, grid_y = 0,0
#********************** GHOST VARIABLES **********************
blinky_x = 40
blinky_y = 38
blinky_direction = 0

inky_x = 300
inky_y = 320
inky_direction = 2


pinky_x = 590
pinky_y =  38
pinky_direction = 2

clyde_x =  345
clyde_y = 320
clyde_direction = 2

direction = 0
counter = 0
flicker = False
turn_validation = [False, False, False, False] # R L U D
direction_command = 0
player_speed = 2
score = 0
powerup = False
power_counter = 0
eaten_ghost = [False, False, False, False]
ghost_respawn_timers = [0, 0, 0, 0]

targets = [(pacman_x, pacman_y), (pacman_x, pacman_y), (pacman_x, pacman_y), (pacman_x, pacman_y)]
blinky_dead  = False
inky_dead = False
pinky_dead = False
clyde_dead = False
blinky_box  = False
inky_box = False
pinky_box = False
clyde_box = False
ghost_speeds = [2, 2, 2, 2]
moving = False
startup_counter = 0
lives = 3
mov = True

#********************************** BEGIN CLASS Ghost DECLARATION ***********************



def get_astar_direction(level, start_x, start_y, target_x, target_y, can_use_gate=False):
    TILE_SIZE = 22
    ROWS = 33
    COLS = 30

    start = (
        max(0, min(ROWS - 1, int(start_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(start_x // TILE_SIZE)))
    )
    goal = (
        max(0, min(ROWS - 1, int(target_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(target_x // TILE_SIZE)))
    )

    if start == goal:
        return None

    def heuristic(r, c):
        return abs(r - goal[0]) + abs(c - goal[1])

    # Priority queue items: (f_score, g_score, row, col, first_dir)
    open_heap = []
    best_g = {start: 0}
    directions = [(0, 1, 0), (0, -1, 1), (-1, 0, 2), (1, 0, 3)]

    start_row, start_col = start
    for dr, dc, dir_code in directions:
        nr, nc = start_row + dr, start_col + dc
        if 0 <= nr < ROWS and 0 <= nc < COLS:
            tile = level[nr][nc]
            if tile < 3 or (tile == 9 and can_use_gate):
                best_g[(nr, nc)] = 1
                heapq.heappush(open_heap, (1 + heuristic(nr, nc), 1, nr, nc, dir_code))

    while open_heap:
        f, g, r, c, first_dir = heapq.heappop(open_heap)

        if (r, c) == goal:
            return first_dir

        # Skip outdated entries if a shorter path to (r, c) was already found
        if g > best_g.get((r, c), float('inf')):
            continue

        for dr, dc, _ in directions:
            nr, nc = r + dr, c + dc
            if 0 <= nr < ROWS and 0 <= nc < COLS:
                tile = level[nr][nc]
                if tile < 3 or (tile == 9 and can_use_gate):
                    new_g = g + 1
                    if new_g < best_g.get((nr, nc), float('inf')):
                        best_g[(nr, nc)] = new_g
                        heapq.heappush(open_heap, (new_g + heuristic(nr, nc), new_g, nr, nc, first_dir))

    return None


def get_bfs_direction(level, start_x, start_y, target_x, target_y, can_use_gate=False):
    TILE_SIZE = 22
    ROWS = len(level)       # 32
    COLS = len(level[0])    # 30

    start = (
        max(0, min(ROWS - 1, int(start_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(start_x // TILE_SIZE)))
    )
    goal = (
        max(0, min(ROWS - 1, int(target_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(target_x // TILE_SIZE)))
    )

    if start == goal:
        return None

    queue = deque()
    visited = {start}
    directions = [(0, 1, 0), (0, -1, 1), (-1, 0, 2), (1, 0, 3)]

    start_row , start_col = start

    for dr, dc, dir_code in directions:
        nr, nc = start_row + dr, start_col + dc
        if 0 <= nr < ROWS and 0 <= nc < COLS:
            tile = level[nr][nc]
            if tile < 3 or (tile == 9 and can_use_gate):
                visited.add((nr, nc))
                queue.append((nr, nc, dir_code))

    while queue:
        r, c, first_dir = queue.popleft()
        if (r, c) == goal:
            return first_dir

        for dr, dc, _ in directions:
            nr, nc = r + dr, c + dc
            if 0 <= nr < ROWS and 0 <= nc < COLS and (nr, nc) not in visited:
                tile = level[nr][nc]
                if tile < 3 or (tile == 9 and can_use_gate):
                    visited.add((nr, nc))
                    queue.append((nr, nc, first_dir))

    return None

def get_dfs_direction(level, start_x, start_y, target_x, target_y, can_use_gate=False):
    TILE_SIZE = 22
    ROWS = len(level)
    COLS = len(level)

    start = (
        max(0, min(ROWS - 1, int(start_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(start_x // TILE_SIZE)))
    )
    goal = (
        max(0, min(ROWS - 1, int(target_y // TILE_SIZE))),
        max(0, min(COLS - 1, int(target_x // TILE_SIZE)))
    )

    if start == goal:
        return None

    stack = []
    visited = {start}
    directions = [(0, 1, 0), (0, -1, 1), (-1, 0, 2), (1, 0, 3)]

    start_row, start_col = start
    for dr, dc, dir_code in directions:
        nr, nc = start_row + dr, start_col + dc
        if 0 <= nr < ROWS and 0 <= nc < COLS:
            tile = level[nr][nc]
            if tile < 3 or (tile == 9 and can_use_gate):
                visited.add((nr, nc))
                stack.append((nr, nc, dir_code))

    while stack:
        r, c, first_dir = stack.pop()  # LIFO: explores the newest branch first
        if (r, c) == goal:
            return first_dir

        for dr, dc, _ in directions:
            nr, nc = r + dr, c + dc
            if 0 <= nr < ROWS and 0 <= nc < COLS and (nr, nc) not in visited:
                tile = level[nr][nc]
                if tile < 3 or (tile == 9 and can_use_gate):
                    visited.add((nr, nc))
                    stack.append((nr, nc, first_dir))

    return None


class Button:
    def __init__(self, txt, pos):
        self.txt = txt
        self.pos = pos
        self.button = pygame.rect.Rect(( self.pos[0], self.pos[1]), (260,40))

    def draw(self):
        pygame.draw.rect(screen, 'light gray', self.button, 0, 5)
        pygame.draw.rect(screen, 'darkgray', self.button, 5, 5)
        text = font.render(self.txt, True, (255,255,255))
        screen.blit(text,(self.pos[0] + 15,self.pos[1] + 7))

    def check_clicked(self):
        if self.button.collidepoint(pygame.mouse.get_pos()) and pygame.mouse.get_pressed()[0]:
            return True
        else:
            return False



class Ghost:
    def __init__(self, x_loc, y_loc, target, speed, img, direct, dead, box, id, respawn_timer = 0):
        self.x_pos = x_loc
        self.y_pos = y_loc
        self.center_x = self.x_pos + 15
        self.center_y = self.y_pos + 15
        self.target = target
        self.speed = speed
        self.img  = img
        self.direct = direct
        self.dead = dead
        self.in_box = box
        self.id = id
        self.respawn_timer = respawn_timer
        self.turns, self.in_box = self.check_collisions()
        self.rect = self.draw()

    def draw(self):

        if (not powerup and not self.dead) or (eaten_ghost[self.id] and powerup and not self.dead):
            screen.blit(self.img, (self.x_pos, self.y_pos))

        elif powerup and not self.dead and not eaten_ghost[self.id]:
            screen.blit(spooked_img, (self.x_pos, self.y_pos))

        else:
            screen.blit(dead_img, (self.x_pos, self.y_pos))

        ghost_rect = pygame.rect.Rect((self.center_x - 9, self.center_y - 9), (18 ,18)) # building a rectangle hit zone around ghost

        return ghost_rect

    # def check_collisions(self):
    #     buffer = 11  # Half of 22px tile size
    #     self.turns = [False, False, False, False]  # [Right, Left, Up, Down]
    #
    #     # 1. Update in_box FIRST so gate (tile 9) checks use current frame data
    #     if 264 < self.center_x < 396 and 275 < self.center_y < 357:
    #         self.in_box = True
    #     else:
    #         self.in_box = False
    #
    #     # 2. Revive eaten ghosts only after descending through the center gate
    #     if self.in_box and self.dead and 315 <= self.center_x <= 345 and self.center_y > 330:
    #         self.dead = False
    #
    #     # 3. Check valid turns inside main maze bounds (Cols 1 to 28)
    #     if 0 < self.center_x // tile_size < 29:
    #         can_use_gate = self.in_box or self.dead
    #
    #         # Vertical movement checks (Up = 2, Down = 3) when aligned horizontally
    #         if 8 <= self.center_x % tile_size <= 14:
    #             tile_down = level[(self.center_y + buffer) // tile_size][self.center_x // tile_size]
    #             if tile_down < 3 or (tile_down == 9 and can_use_gate):
    #                 self.turns[3] = True
    #
    #             tile_up = level[(self.center_y - buffer) // tile_size][self.center_x // tile_size]
    #             if tile_up < 3 or (tile_up == 9 and can_use_gate):
    #                 self.turns[2] = True
    #
    #         # Horizontal movement checks (Left = 1, Right = 0) when aligned vertically
    #         if 8 <= self.center_y % tile_size <= 14:
    #             tile_left = level[self.center_y // tile_size][(self.center_x - buffer) // tile_size]
    #             if tile_left < 3 or (tile_left == 9 and can_use_gate):
    #                 self.turns[1] = True
    #
    #             tile_right = level[self.center_y // tile_size][(self.center_x + buffer) // tile_size]
    #             if tile_right < 3 or (tile_right == 9 and can_use_gate):
    #                 self.turns[0] = True
    #     else:
    #         # Allow horizontal movement through the side warp tunnels
    #         self.turns[0] = True
    #         self.turns[1] = True
    #
    #     return self.turns, self.in_box


    def check_collisions(self):
        buffer = 11 # collision sensor
        self.turns = [False, False, False, False] # reset turn right / left / up / down

        # GHOST HOUSE BOUNDARIES  ***************************
        if 264 < self.center_x < 396 and 308 < self.center_y < 370:
            self.in_box = True
            if self.respawn_timer == 0:
                self.respawn_timer = pygame.time.get_ticks()
            elif pygame.time.get_ticks() - self.respawn_timer >= 2000:
                self.respawn_timer = 0

        else:
            self.in_box = False

        if self.in_box and self.dead and  315 <= self.center_x <= 345 and self.center_y >= 340:
            self.dead = False

        if 0 < self.center_x // tile_size < 29:
            #  main collision checks
            if level[(self.center_y - buffer)// tile_size][self.center_x//tile_size] == 9:

                self.turns[2] = True

            if self.direct == 2 or self.direct == 3:  # if going up or down

                if 8 <= self.center_x % tile_size <= 14: # Makes sure ghost is horizontally centered (move u/d)
                    if level[(self.center_y + buffer) // tile_size][self.center_x // tile_size] < 3 \
                            or (level[(self.center_y + buffer) // tile_size][self.center_x // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[3] = True  # can we go down?

                    if level[(self.center_y - buffer) // tile_size][self.center_x // tile_size] < 3 \
                            or (level[(self.center_y - buffer) // tile_size][self.center_x // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[2] = True  # can we go up?

                if 8 <= self.center_y % tile_size <= 14: # Makes sure ghost is veritically centered (move R/L)
                    if level[self.center_y // tile_size][(self.center_x - buffer) // tile_size] < 3 \
                            or (level[self.center_y // tile_size][(self.center_x - buffer) // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[1] = True  # Allows for left turning 'self.center_x - buffer

                    if level[self.center_y // tile_size][(self.center_x + buffer) // tile_size] < 3 \
                            or (level[self.center_y // tile_size][(self.center_x + buffer) // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[0] = True  # Allows for right turning 'self.center_x - buffer

            # Moving Horizontally (Right = 0, Left = 1)
            if self.direct == 0 or self.direct == 1:
                if 8 <= self.center_x % tile_size <= 14:
                    if level[(self.center_y + buffer) // tile_size][self.center_x // tile_size] < 3 \
                            or (level[(self.center_y + buffer) // tile_size][self.center_x // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[3] = True  # can we turn down?

                    if level[(self.center_y - buffer) // tile_size][self.center_x // tile_size] < 3 \
                            or (level[(self.center_y - buffer) // tile_size][self.center_x // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[2] = True  # can we turn up?

                if 8 <= self.center_y % tile_size <= 14:
                    if level[self.center_y // tile_size][(self.center_x - buffer) // tile_size] < 3 \
                            or (level[self.center_y // tile_size][(self.center_x - buffer) // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[1] = True  # can we go left?

                    if level[self.center_y // tile_size][(self.center_x + buffer) // tile_size] < 3 \
                            or (level[self.center_y // tile_size][(self.center_x + buffer) // tile_size] == 9
                                and (self.in_box or self.dead)):
                        self.turns[0] = True  # can we go right?
        else:
            self.turns[0] = True
            self.turns[1] = True


        return self.turns, self.in_box

    def move_blinky(self):
        # Directions: 0 = right, 1 = left, 2 = up, 3 = down
        offset_x = self.center_x - self.x_pos
        offset_y = self.center_y - self.y_pos

        # 1. Guide dead ghosts from the corridor above (Row 12, y=252) straight down into the box center (y=326)
        if self.dead and 315 <= self.center_x <= 345 and 264 <= self.center_y <= 340:
            self.x_pos = 330 - offset_x
            self.direct = 3
            self.y_pos += self.speed
            return self.x_pos, self.y_pos, self.direct

        # 2. Guide revived ghosts out of the ghost house (264 < x < 396, 294 < y < 357)
        if (
                not self.dead
                and 264 < self.center_x < 396
                and 275 < self.center_y < 357
        ):
            # First align horizontally with the gate center (x = 330)
            if abs(self.center_x - 330) > self.speed:
                if self.center_x < 330:
                    self.direct = 0
                    self.x_pos += self.speed
                else:
                    self.direct = 1
                    self.x_pos -= self.speed
            # Once aligned, move straight up through the gate (y = 283) into Row 12 (center_y = 262)
            else:
                self.x_pos = 330 - offset_x
                self.direct = 2
                self.y_pos -= self.speed
                if self.center_y <= 275:
                    self.y_pos = 275  - offset_y
                    self.direct = 0  if self.target[0] > 330 else 1
            return self.x_pos, self.y_pos, self.direct

        # 3. Standard maze movement (using center_x and center_y for accurate tile alignment)
        if self.direct == 0:
            if self.target[0] > self.center_x and self.turns[0]:
                self.x_pos += self.speed
            elif not self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[0]:
                self.x_pos += self.speed
        elif self.direct == 1:
            if self.target[0] < self.center_x and self.turns[1]:
                self.x_pos -= self.speed
            elif not self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[1]:
                self.x_pos -= self.speed
        elif self.direct == 2:
            if self.target[1] < self.center_y and self.turns[2]:
                self.y_pos -= self.speed
            elif not self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[2]:
                self.y_pos -= self.speed

        elif self.direct == 3:
            if self.target[1] > self.center_y and self.turns[3]:
                self.y_pos += self.speed
            elif not self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[3]:
                self.y_pos += self.speed

        # Symmetrical warp tunnel wrap (Row 15, y = 315 to 336)
        if self.x_pos < -22:
            self.x_pos = 660
        elif self.x_pos > 660:
            self.x_pos = -22

        return self.x_pos, self.y_pos, self.direct

    def move_inky(self):
        # Directions: 0 = right, 1 = left, 2 = up, 3 = down
        offset_x = self.center_x - self.x_pos
        offset_y = self.center_y - self.y_pos

        # 1. Guide dead ghosts from the corridor above (Row 12, y=252) straight down into the box center (y=326)
        if self.dead and 315 <= self.center_x <= 345 and 264 <= self.center_y <= 340:
            self.x_pos = 330 - offset_x
            self.direct = 3
            self.y_pos += self.speed
            return self.x_pos, self.y_pos, self.direct

        # 2. Guide revived ghosts out of the ghost house (264 < x < 396, 294 < y < 357)
        if (
                not self.dead
                and 264 < self.center_x < 396
                and 275 < self.center_y < 357
        ):
            # First align horizontally with the gate center (x = 330)
            if abs(self.center_x - 330) > self.speed:
                if self.center_x < 330:
                    self.direct = 0
                    self.x_pos += self.speed
                else:
                    self.direct = 1
                    self.x_pos -= self.speed
            # Once aligned, move straight up through the gate (y = 283) into Row 12 (center_y = 262)
            else:
                self.x_pos = 330 - offset_x
                self.direct = 2
                self.y_pos -= self.speed
                if self.center_y <= 275:
                    self.y_pos = 275  - offset_y
                    self.direct = 0  if self.target[0] > 330 else 1
            return self.x_pos, self.y_pos, self.direct

        # 3. Standard maze movement (using center_x and center_y for accurate tile alignment)
        if self.direct == 0:
            if self.target[0] > self.center_x and self.turns[0]:
                self.x_pos += self.speed
            elif not self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                else:
                    self.x_pos += self.speed

        elif self.direct == 1:
            if self.target[1] > self.center_y and self.turns[3]:
                self.direct = 3
                self.y_pos += self.speed
            elif self.target[0] < self.center_x and self.turns[1]:
                self.x_pos -= self.speed
            elif not self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                else:
                    self.x_pos -= self.speed

        elif self.direct == 2:
            if self.target[1] < self.center_y and self.turns[2]:
                self.direct = 2
                self.y_pos -= self.speed
            elif not self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[2]:
                self.y_pos -= self.speed

        elif self.direct == 3:
            if self.target[1] > self.center_y and self.turns[3]:
                self.y_pos += self.speed
            elif not self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[3]:
                self.y_pos += self.speed

        # Symmetrical warp tunnel wrap (Row 15, y = 315 to 336)
        if self.x_pos < -22:
            self.x_pos = 660
        elif self.x_pos > 660:
            self.x_pos = -22

        return self.x_pos, self.y_pos, self.direct

    def move_pinky(self):
        # Directions: 0 = right, 1 = left, 2 = up, 3 = down
        offset_x = self.center_x - self.x_pos
        offset_y = self.center_y - self.y_pos

        # 1. Guide dead ghosts from the corridor above (Row 12, y=252) straight down into the box center (y=326)
        if self.dead and 315 <= self.center_x <= 345 and 264 <= self.center_y <= 340:
            self.x_pos = 330 - offset_x
            self.direct = 3
            self.y_pos += self.speed
            return self.x_pos, self.y_pos, self.direct

        # 2. Guide revived ghosts out of the ghost house (264 < x < 396, 294 < y < 357)
        if (
                not self.dead
                and 264 < self.center_x < 396
                and 275 < self.center_y < 357
        ):
            # First align horizontally with the gate center (x = 330)
            if abs(self.center_x - 330) > self.speed:
                if self.center_x < 330:
                    self.direct = 0
                    self.x_pos += self.speed
                else:
                    self.direct = 1
                    self.x_pos -= self.speed
            # Once aligned, move straight up through the gate (y = 283) into Row 12 (center_y = 262)
            else:
                self.x_pos = 330 - offset_x
                self.direct = 2
                self.y_pos -= self.speed
                if self.center_y <= 275:
                    self.y_pos = 275  - offset_y
                    self.direct = 0  if self.target[0] > 330 else 1
            return self.x_pos, self.y_pos, self.direct

        # 3. Standard maze movement (using center_x and center_y for accurate tile alignment)
        if self.direct == 0:
            if self.target[0] > self.center_x and self.turns[0]:
                self.x_pos += self.speed
            elif not self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[0]:
                self.x_pos += self.speed

        elif self.direct == 1:
            if self.target[1] > self.center_y and self.turns[3]:
                self.direct = 3
                self.y_pos += self.speed
            elif self.target[0] < self.center_x and self.turns[1]:
                self.x_pos -= self.speed
            elif not self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                else:
                    self.x_pos -= self.speed

        elif self.direct == 2:
            if self.target[0] < self.center_x and self.turns[1]:
                self.direct = 1
                self.x_pos -= self.speed
            elif self.target[1] < self.center_y and self.turns[2]:
                self.y_pos -= self.speed
            elif not self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                else:
                    self.y_pos -= self.speed

        elif self.direct == 3:
            if self.target[1] > self.center_y and self.turns[3]:
                self.y_pos += self.speed
            elif not self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                else:
                    self.y_pos += self.speed

        # Symmetrical warp tunnel wrap (Row 15, y = 315 to 336)
        if self.x_pos < -22:
            self.x_pos = 660
        elif self.x_pos > 660:
            self.x_pos = -22

        return self.x_pos, self.y_pos, self.direct

    def move_clyde(self):
        # Directions: 0 = right, 1 = left, 2 = up, 3 = down
        offset_x = self.center_x - self.x_pos
        offset_y = self.center_y - self.y_pos

        # 1. Guide dead ghosts from the corridor above (Row 12, y=252) straight down into the box center (y=326)
        if self.dead and 315 <= self.center_x <= 345 and 264 <= self.center_y <= 340:
            self.x_pos = 330 - offset_x
            self.direct = 3
            self.y_pos += self.speed
            return self.x_pos, self.y_pos, self.direct

        # 2. Guide revived ghosts out of the ghost house (264 < x < 396, 294 < y < 357)
        if (
                not self.dead
                and 264 < self.center_x < 396
                and 275 < self.center_y < 374 # 357 before
        ):
            # First align horizontally with the gate center (x = 330)
            if abs(self.center_x - 330) > self.speed:
                if self.center_x < 330:
                    self.direct = 0
                    self.x_pos += self.speed
                else:
                    self.direct = 1
                    self.x_pos -= self.speed
            # Once aligned, move straight up through the gate (y = 283) into Row 12 (center_y = 262)
            else:
                self.x_pos = 330 - offset_x
                self.direct = 2
                self.y_pos -= self.speed
                if (self.y_pos + offset_y) <= 275: # used self.center_y before
                    self.y_pos = 275  - offset_y
                    self.direct = 0  if self.target[0] > 330 else 1
            return self.x_pos, self.y_pos, self.direct

        # 3. Standard maze movement (using center_x and center_y for accurate tile alignment)
        if self.direct == 0:
            if self.target[0] > self.center_x and self.turns[0]:
                self.x_pos += self.speed
            elif not self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
            elif self.turns[0]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                else:
                    self.x_pos += self.speed

        elif self.direct == 1:
            if self.target[1] > self.center_y and self.turns[3]:
                self.direct = 3
                self.y_pos += self.speed
            elif self.target[0] < self.center_x and self.turns[1]:
                self.x_pos -= self.speed
            elif not self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[1]:
                if self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                else:
                    self.x_pos -= self.speed

        elif self.direct == 2:
            if self.target[0] < self.center_x and self.turns[1]:
                self.direct = 1
                self.x_pos -= self.speed
            elif self.target[1] < self.center_y and self.turns[2]:
                self.y_pos -= self.speed
            elif not self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] > self.center_y and self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[3]:
                    self.direct = 3
                    self.y_pos += self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[2]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                else:
                    self.y_pos -= self.speed

        elif self.direct == 3:
            if self.target[1] > self.center_y and self.turns[3]:
                self.y_pos += self.speed
            elif not self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.target[1] < self.center_y and self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[2]:
                    self.direct = 2
                    self.y_pos -= self.speed
                elif self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                elif self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
            elif self.turns[3]:
                if self.target[0] > self.center_x and self.turns[0]:
                    self.direct = 0
                    self.x_pos += self.speed
                elif self.target[0] < self.center_x and self.turns[1]:
                    self.direct = 1
                    self.x_pos -= self.speed
                else:
                    self.y_pos += self.speed

        # Symmetrical warp tunnel wrap (Row 15, y = 330 to 352)
        if self.x_pos < -22:
            self.x_pos = 660
        elif self.x_pos > 660:
            self.x_pos = -22

        return self.x_pos, self.y_pos, self.direct

    def move_ghost(self):
        # Directions: 0 = Right, 1 = Left, 2 = Up, 3 = Down
        offset_x = self.center_x - self.x_pos  # 15 for 30x30 sprites
        offset_y = self.center_y - self.y_pos  # 15 for 30x30 sprites

        # 1. DEAD EYES ENTRY: Drop from Row 12 above gate (Y=264) down to box center (Y=335)
        if self.dead and 315 <= self.center_x <= 345 and 264 <= self.center_y < 340:
            self.x_pos = 330 - offset_x
            self.direct = 3
            self.y_pos += self.speed
            if self.center_y >= 340:
                self.dead = False
            return self.x_pos, self.y_pos, self.direct

        # 2. ALIVE BOX EXIT: Align with X=330, rise through gate to Row 12 center (Y=275)
        if not self.dead and 264 < self.center_x < 396 and 275 < self.center_y < 374:
            if abs(self.center_x - 330) > self.speed:
                if self.center_x < 330:
                    self.direct = 0
                    self.x_pos += self.speed
                else:
                    self.direct = 1
                    self.x_pos -= self.speed
            else:
                self.x_pos = 330 - offset_x
                self.direct = 2
                self.y_pos -= self.speed
                if self.center_y <= 275:
                    self.y_pos = 275 - offset_y
                    self.direct = 0 if self.target > 330 else 1
            return self.x_pos, self.y_pos, self.direct

        # 3. SMART BFS NAVIGATION AT TILE INTERSECTIONS
        # Aim for the hallway right above the gate (330, 275) if dead; otherwise use self.target
        goal_x, goal_y = (330, 275) if self.dead else self.target

        # Only query BFS when centered inside a tile so turns snap cleanly
        if 7 <= self.center_x % 22 <= 15 and 7 <= self.center_y % 22 <= 15:
            can_use_gate = (self.in_box or self.dead)
            if self.dead or self.id == 0:  # Blinky & Dead Eyes -> A*
                best_dir = get_astar_direction(level, self.center_x, self.center_y, goal_x, goal_y, can_use_gate)
            elif self.id in (1, 2):  # Inky & Pinky -> BFS
                best_dir = get_bfs_direction(level, self.center_x, self.center_y, goal_x, goal_y, can_use_gate)
            else:  # Clyde -> DFS
                best_dir = get_dfs_direction(level, self.center_x, self.center_y, goal_x, goal_y, can_use_gate)

            # best_dir = get_bfs_direction(
            #     level,
            #     self.center_x,
            #     self.center_y,
            #     goal_x,
            #     goal_y,
            #     can_use_gate=(self.in_box or self.dead)
            # )

            # Prevent 180-degree instant reversals unless hitting a dead end
            opposite = {0: 1, 1: 0, 2: 3, 3: 2}[self.direct]

            if best_dir is not None and (self.dead or best_dir != opposite):
                if best_dir != self.direct:
                    # Snap to exact tile center (11, 11) before turning so walls are never clipped
                    self.x_pos = (self.center_x // 22) * 22 + 11 - offset_x
                    self.y_pos = (self.center_y // 22) * 22 + 11 - offset_y
                self.direct = best_dir
            elif not self.turns[self.direct]:
                # Fallback if current path is blocked and BFS returned None or opposite
                for d in (0, 1, 2, 3):
                    if self.turns[d] and d != opposite:
                        self.direct = d
                        break
                else:
                    # True dead end: allow 180-degree reversal
                    if self.turns[opposite]:
                        self.direct = opposite

            # Snap perpendicular axis to the exact tile center (11) when turning
            if self.direct in (0, 1):
                tile_center_y = (self.center_y // 22) * 22 + 11
                self.y_pos = tile_center_y - offset_y
            else:
                tile_center_x = (self.center_x // 22) * 22 + 11
                self.x_pos = tile_center_x - offset_x

        # 4. ADVANCE POSITION IN CHOSEN DIRECTION
        if self.direct == 0 and self.turns[0]:
            self.x_pos += self.speed
        elif self.direct == 1 and self.turns[1]:
            self.x_pos -= self.speed
        elif self.direct == 2 and self.turns[2]:
            self.y_pos -= self.speed
        elif self.direct == 3 and self.turns[3]:
            self.y_pos += self.speed

        # 5. SYMMETRICAL WARP TUNNEL WRAP
        if self.x_pos < -22:
            self.x_pos = 660
        elif self.x_pos > 660:
            self.x_pos = -22

        return self.x_pos, self.y_pos, self.direct



#*********************** END OF CLASS Ghost  DECLARATION **********************************


screen = pygame.display.set_mode((width, height)) #passes the variables for width and height
#creates and displays the graphical window
pygame.display.set_caption("COMP-4010_MW-99753 Pac-Man Game Project: K Gooding")
timer=pygame.time.Clock() #sets up the game clock speed
fps = 60 #sets up the maximum frames per second

font = pygame.font.Font('freesansbold.ttf', 20) #specifies the font type
level = copy.deepcopy(boards)


#*******************************    FUNCTION DEFINITIONS  *****************************************

def start_game():
    button = Button('Start Game', (160,400))
    button.draw()
    return button.check_clicked()

def create_board_surface(level, color):
    board_surface = pygame.Surface((width, height-50))
    board_surface.fill('black')
    center_by = 0
    center_bx = 0
    for i, row in enumerate(level):
        y =  i * tile_size
        center_by = y + half_tile

        for j, tile in enumerate(row):
            if tile <  3:
                continue #skip  empty tiles 0 and pellets (1,2)
            x = j * tile_size
            center_bx = x + half_tile
            if tile == 3:
                pygame.draw.line(board_surface, color, (center_bx, y), (center_bx, y + tile_size), 3)
            elif tile == 4:
                pygame.draw.line(board_surface, color, (x, center_by), (x + tile_size, center_by), 3)
            elif tile == 5:
                pygame.draw.arc(board_surface, color, [x - (tile_size * 0.4) - 2, center_by, tile_size, tile_size], 0,
                                PI / 2, 3)
            elif tile == 6:
                pygame.draw.arc(board_surface, color, [center_bx, center_by, tile_size, tile_size], PI / 2, PI, 3)
            elif tile == 7:
                pygame.draw.arc(board_surface, color, [center_bx, y - (0.4 * tile_size), tile_size, tile_size], PI,
                                3 * PI / 2, 3)
            elif tile == 8:
                pygame.draw.arc(board_surface, color,
                                [x - (tile_size * 0.4) - 2, y - (0.4 * tile_size), tile_size, tile_size], 3 * PI / 2,
                                2 * PI, 3)
            elif tile == 9:
                pygame.draw.line(board_surface, 'white', (x, center_by), (x + tile_size, center_by), 3)

    return board_surface

def draw_new_board(level, board_surface):
    screen.blit(board_surface, (0, 0)) # creates prerendered screen

    for i, row in enumerate(level):
        center_by = (i * tile_size) + half_tile

        for j, tile in enumerate(row):
            if tile == 1:
                center_bx = (j * tile_size) + half_tile
                pygame.draw.circle(screen, 'white', (center_bx, center_by), 4)
            elif tile == 2 and not flicker:
                center_bx = (j * tile_size) + half_tile
                pygame.draw.circle(screen, 'white', (center_bx, center_by), 10)

    return


def draw_board(level):
    num1 = ((height -50) // 32)
    num2 = (width // 30) # the double // is the floor command to ensure an integer result
    for i in range(len(level)):
       for j in range(len(level[i])):
           if level[i][j] == 1:
               pygame.draw.circle(screen,'white',(j * tile_size + half_tile, i * tile_size + half_tile), 4)
                # the above method takes the surface to draw the circle, what color to makeit
                # the x and y center position of the square and the radius of 4.
           elif level[i][j] == 2 and not flicker:
               pygame.draw.circle(screen, 'white', (j * tile_size + half_tile, i * tile_size + half_tile), 10)
           elif level[i][j] == 3:
               pygame.draw.line(screen, color, (j * tile_size + half_tile, i * tile_size),
                                (j * tile_size +  half_tile, i * tile_size + tile_size), 3)

           elif level[i][j] == 4:
               pygame.draw.line(screen, color, (j * tile_size, i * tile_size + half_tile),
                                (j * tile_size + tile_size, i * tile_size + half_tile), 3)

           elif level[i][j] == 5:
               pygame.draw.arc(screen,color, [(j * tile_size - (tile_size * 0.4)) -2, (i * tile_size + half_tile), tile_size
                                              , tile_size], 0, PI/2,3)
           elif level[i][j] == 6:
               pygame.draw.arc(screen,color, [(j * tile_size + half_tile) , (i * tile_size + half_tile), tile_size
                                              , tile_size], PI/2, PI, 3)
           elif level[i][j] == 7:
               pygame.draw.arc(screen,color, [(j * tile_size + half_tile) , (i*tile_size - (0.4 * tile_size)), tile_size
                                              , tile_size], PI, 3*PI/2,3)
           elif level[i][j] == 8:
               pygame.draw.arc(screen,color, [(j * tile_size - (tile_size * 0.4)) -2, (i*tile_size - (0.4 * tile_size)), tile_size
                                              , tile_size], 3*PI /2, 2*PI,3)

           elif level[i][j] == 9:
               pygame.draw.line(screen, 'white', (j * tile_size, i * tile_size + half_tile),
                                (j * tile_size + tile_size, i * tile_size + half_tile), 3)

def draw_pacman():
#this section of code draws Pacman in different orientations
# Right -0 Left - 1, Up - 2, Down - 3,
    if direction_command == 0:
        screen.blit(pacman_Images[counter // 5],(pacman_x, pacman_y))
    elif direction_command == 1:
        screen.blit(pygame.transform.flip(pacman_Images[counter // 5],True,False),(pacman_x, pacman_y))
    elif direction_command == 2:
        screen.blit(pygame.transform.rotate(pacman_Images[counter // 5],90),(pacman_x, pacman_y))
    elif direction_command == 3:
        screen.blit(pygame.transform.rotate(pacman_Images[counter // 5],270),(pacman_x, pacman_y))

def draw_misc():


    score_text = font.render(f'score: {score}', True, 'green')
    screen.blit(score_text,(10,750)) # blit block transfer or put on screen
    if powerup:
        pygame.draw.circle(screen,'blue', (150,750), 10)

    for i in range(lives):
        screen.blit(pygame.transform.scale(pacman_Images[0],(20,20)),(300 + i * 40, 740))

    if game_over:
        pygame.draw.rect(screen,'white', [100, 363, 500, 200], 0, 10)
        pygame.draw.rect(screen,'grey', [110, 375, 480, 180], 0, 10)
        game_over_text = font.render('GAME OVER', True, 'blue')
        screen.blit(game_over_text,(300,400))
        game_lose.play()
        main.moving = False

    if victory:
        pygame.draw.rect(screen,'white', [100, 363, 500, 20], 0, 10)
        pygame.draw.rect(screen,'black', [110, 375, 480, 180], 0, 10)
        game_over_text = font.render('You Win', True, 'white')
        screen.blit(game_over_text,(300,400))
        game_win.play()
        main.moving = False

def bfs_shortest_path(grid, start, goal, allow_gate=False):
    rows, cols = len(grid), len(grid)

    def is_walkable(r, c):
        val = grid[r][c]
        return val < 3 or (allow_gate and val == 9)

    if not (0 <= start < rows and 0 <= start < cols) or not is_walkable(start, start):
        return None
    if not (0 <= goal < rows and 0 <= goal < cols) or not is_walkable(goal, goal):
        return None

    queue = deque([start])
    came_from = {start: None}
    directions = [(-1, 0), (1, 0), (0, -1), (0, 1)]

    while queue:
        current = queue.popleft()
        if current == goal:
            path = []
            while current is not None:
                path.append(current)
                current = came_from[current]
            return path[::-1]

        r, c = current
        for dr, dc in directions:
            nr, nc = r + dr, c + dc
            if 0 <= nr < rows and 0 <= nc < cols:
                if is_walkable(nr, nc) and (nr, nc) not in came_from:
                    came_from[(nr, nc)] = current
                    queue.append((nr, nc))
    return None


def get_bfs_step(ghost_x, ghost_y, goal_target, is_dead, in_box, tile_size=22):
    # Let your box entry/exit autopilot handle ghosts already inside the house
    if in_box:
        return goal_target

    start_cell = (int(ghost_y // tile_size), int(ghost_x // tile_size))
    goal_cell = (
        max(0, min(len(boards) - 1, int(goal_target // tile_size))),
        max(0, min(len(boards) - 1, int(goal_target // tile_size)))
    )

    path = bfs_shortest_path(boards, start_cell, goal_cell, allow_gate=is_dead)

    # Return the pixel center of the immediate next step (path)
    if path and len(path) > 1:
        next_row, next_col = path
        return (next_col * tile_size + tile_size // 2,
                next_row * tile_size + tile_size // 2)

    return goal_target

def check_position(centerx, centery):
    turns = [False, False, False, False]
    TILE_SIZE = 22
    sensor = 11 #adjustment factor
    # checks collisions based on center x and center y +/- factor
    if centerx // TILE_SIZE < 29:
        if direction == 0:
            if level[centery//TILE_SIZE][(centerx - sensor)// TILE_SIZE] <3:
                turns[1] = True
        if direction == 1:
            if level[centery//TILE_SIZE][(centerx + sensor)// TILE_SIZE] <3:
                turns[0] = True
        if direction == 2:
            if level[(centery + sensor)//TILE_SIZE][(centerx)// TILE_SIZE] <3:
                turns[3] = True
        if direction == 3:
            if level[(centery -sensor)//TILE_SIZE][(centerx)// TILE_SIZE] <3:
                turns[2] = True
# The following code checks up and down direction

        if direction == 2 or direction == 3:

            if 8 <= (centerx % TILE_SIZE) <= 14:
                if level[(centery + sensor) // TILE_SIZE][centerx // TILE_SIZE] < 3:
                    turns[3] = True
                if level[(centery - sensor) // TILE_SIZE][centerx // TILE_SIZE] < 3:
                    turns[2] = True

            if 8 <= (centery % TILE_SIZE) <= 14:
                if level[centery  // TILE_SIZE][(centerx - TILE_SIZE) // TILE_SIZE] < 3:
                    turns[1] = True
                if level[centery // TILE_SIZE][(centerx + TILE_SIZE )// TILE_SIZE] < 3:
                    turns[0] = True

        if direction == 0 or direction == 1:

            if 8 <= (centerx % TILE_SIZE) <= 14:
                if level[(centery + TILE_SIZE) // TILE_SIZE][centerx // TILE_SIZE] < 3:
                    turns[3] = True
                if level[(centery - TILE_SIZE) // TILE_SIZE][centerx // TILE_SIZE] < 3:
                    turns[2] = True

            if 8 <= (centery % TILE_SIZE) <= 14:
                if level[centery // TILE_SIZE][(centerx - sensor) // TILE_SIZE] < 3:
                    turns[1] = True
                if level[centery // TILE_SIZE][(centerx + sensor) // TILE_SIZE] < 3:
                    turns[0] = True


    else:
        turns[0] = True
        turns[1] = True
    return turns

def move_pacman(play_x, play_y):
    # R L U D
    if direction == 0 and turn_validation[0]:
        play_x += player_speed
    elif direction == 1 and turn_validation[1]:
        play_x -= player_speed

    # making the changes for y
    if direction == 2 and turn_validation[2]:
        play_y -= player_speed
    elif direction == 3 and turn_validation[3]:
        play_y += player_speed

    return play_x, play_y


def get_targets(blink_x, blink_y, ink_x, ink_y, pink_x, pink_y, clyd_x, clyd_y):
    runaway_x = 605 if pacman_x < 330 else 55
    runaway_y = 671 if pacman_y < 352 else 55


    return_target = (330, 341)

    if powerup:
        if not blinky.dead and not eaten_ghost[0]:
            blink_target = (runaway_x, runaway_y)
        elif not blinky.dead and eaten_ghost[0]:
            if 315 < blink_x < 345 and 264 < blink_y < 335:
                blink_target = (330, 100)
            else:
                blink_target = (pacman_x, pacman_y)
        else:
            blink_target = return_target

        if not inky.dead and not eaten_ghost[1]:
            ink_target = (runaway_x, pacman_y)
        elif not inky.dead and eaten_ghost[1]:
            if 315 < ink_x < 345 and 264 < ink_y < 335:
                ink_target = (330, 100)
            else:
                ink_target = (pacman_x, pacman_y)
        else:
            ink_target = return_target

        if not pinky.dead and not eaten_ghost[2]:
            pink_target = (pacman_x, runaway_y)
        elif not pinky.dead and eaten_ghost[2]:
            if 315 < pink_x < 345 and 264 < pink_y < 335:
                pink_target = (330, 100)
            else:
                pink_target = (pacman_x, pacman_y)
        else:
            pink_target = return_target

        if not clyde.dead and not eaten_ghost[3]:
            clyd_target = (407, 539)
        elif not clyde.dead and eaten_ghost[3]:
            if 315 < clyd_x < 345 and 264 < clyd_y < 335:
                clyd_target = (330, 100)
            else:
                clyd_target = (pacman_x, pacman_y)
        else:
            clyd_target = return_target
    else:
        if not blinky.dead:
            if 315 < blink_x < 345 and 264 < blink_y < 335:
                blink_target = (330, 143)
            else:
                blink_target = (pacman_x, pacman_y)
        else:
            blink_target = return_target

        if not inky.dead:
            if 315 < ink_x < 345 and 264 < ink_y < 335:
                ink_target = (330, 143)
            else:
                ink_target = (pacman_x, pacman_y)
        else:
            ink_target = return_target

        if not pinky.dead:
            if 315 < pink_x < 345 and 264 < pink_y < 335:
                pink_target = (330, 143)
            else:
                pink_target = (pacman_x, pacman_y)
        else:
            pink_target = return_target

        if not clyde.dead:
            if 315 < clyd_x < 345 and 264 < clyd_y < 335:
                clyd_target = (330, 143)
            else:
                clyd_target = (pacman_x, pacman_y)
        else:
            clyd_target = return_target

    return [blink_target, ink_target, pink_target, clyd_target]


def check_pellets(scor, pw, pw_count, eaten_ghost):



    if 0 < pacman_x < 600:
        if level[center_y // tile_size][center_x // tile_size] == 1:
            level[center_y // tile_size][center_x // tile_size] = 0
            hit.play()
            scor += 10
        if level[center_y // tile_size][center_x // tile_size] == 2:
            level[center_y // tile_size][center_x // tile_size] = 0
            boost.play()
            scor += 50
            pw = True
            pw_count = 0
            eaten_ghost =[False, False, False, False]
    return scor, pw, pw_count, eaten_ghost



#******************************  END OF FUNCTION DEFINITIONS ************************



#*************** This section is the game engine ******************

run = True

board_surface = create_board_surface(level, color)
while run:

    # print(f"pixels: ({pinky_x}, {pinky_y}) | Grid: ({grid_x}, {grid_y})")
    timer.tick(fps)
    if counter < 19:
        counter += 1
        if counter > 3:
            flicker = False
    else:
        counter = 0
        flicker = True # controls the flashing dots


    if powerup and  power_counter < 600:
        power_counter += 1

    elif powerup and power_counter >= 600:
        power_counter = 0
        powerup = False
        eaten_ghost = [False, False, False, False]

    if startup_counter < 120 and not game_over and not victory:
        moving = False
        startup_counter += 1

    else:
        moving = True

    screen.fill('black')
    draw_new_board(level,board_surface)
    #draw_board(level) #function to create the tile board
    pygame.draw.circle(screen, "yellow", (255, 305), 5)  # top left
    pygame.draw.circle(screen, "yellow", (405, 305), 5)  # top right
    pygame.draw.circle(screen, "yellow", (255, 380), 5)  # bottom left
    pygame.draw.circle(screen, "yellow", (405, 380), 5)  # bottom right
    #pygame.draw.circle(screen,"orange", (330,336),10)

    center_x = pacman_x + 15
    center_y = pacman_y + 15

    if powerup:
        ghost_speeds = [1 ,1 ,1 ,1]

    else:
        ghost_speeds = [2, 2, 2, 2]

    if eaten_ghost[0]:
        ghost_speeds[0] = 2

    if eaten_ghost[1]:
        ghost_speeds[1] = 2

    if eaten_ghost[2]:
        ghost_speeds[2] = 2

    if eaten_ghost[3]:
        ghost_speeds[3] = 2


    if blinky_dead:
        ghost_speeds[0] = 4

    if inky_dead:
        ghost_speeds[1] = 4

    if pinky_dead:
        ghost_speeds[2] = 4

    if clyde_dead:
        ghost_speeds[3] = 4

    victory = True
    for i in range(len(level)):
        if 1 in level[i] or 2 in  level[i]:
            victory = False







    player_circle = pygame.draw.circle(screen, 'black', (center_x, center_y), 15, 2)


    draw_pacman() # function to create the Pacman character.

    #******************************* GHOST CHARACTER CREATION ****************************************

    blinky = Ghost(blinky_x, blinky_y, targets[0],ghost_speeds[0], blinky_img,
                  blinky_direction, blinky_dead, blinky_box, 0)

    inky = Ghost(inky_x, inky_y, targets[1], ghost_speeds[1], inky_img,
                  inky_direction, inky_dead, inky_box, 1)

    pinky = Ghost(pinky_x, pinky_y, targets[2], ghost_speeds[2], pinky_img,
                  pinky_direction, pinky_dead, pinky_box, 2)

    clyde = Ghost(clyde_x, clyde_y, targets[3], ghost_speeds[3], clyde_img,
                  clyde_direction, clyde_dead, clyde_box, 3)

    draw_misc()

    targets = get_targets(blinky_x, blinky_y, inky_x, inky_y, pinky_x, pinky_y, clyde_x, clyde_y)




    turn_validation = check_position(center_x, center_y)
    if moving:
        pacman_x, pacman_y = move_pacman(pacman_x, pacman_y)
        # grid_x, grid_y = (pinky_x//22) , (pinky_x//22)
        if not blinky_dead and not blinky.in_box:
            blinky_x, blinky_y, blinky_direction = blinky.move_blinky()
        else:
            blinky_x, blinky_y, blinky_direction = blinky.move_ghost()
        if not inky_dead and not inky.in_box:
            inky_x, inky_y, inky_direction = inky.move_inky()
        else:
            inky_x, inky_y, inky_direction = inky.move_ghost()
        if not pinky_dead and not pinky.in_box:
            pinky_x, pinky_y, pinky_direction = pinky.move_pinky()
        else:
            pinky_x, pinky_y, pinky_direction = pinky.move_ghost()
        if not clyde_dead and not clyde.in_box:
            clyde_x, clyde_y, clyde_direction = clyde.move_clyde()
        else:
            clyde_x, clyde_y, clyde_direction = clyde.move_ghost()


    #pygame.draw.circle(screen,'yellow',(center_x, center_y),2)

    score , powerup, power_counter, eaten_ghost = check_pellets(score, powerup, power_counter, eaten_ghost)

    #Pac-man / Ghost collisions

    if not powerup:
        if(player_circle.colliderect(blinky.rect) and not blinky_dead) or \
                (player_circle.colliderect(inky.rect) and not inky_dead) or \
                (player_circle.colliderect(pinky.rect) and not pinky_dead) or \
                (player_circle.colliderect(clyde.rect) and not clyde_dead):
            if lives > 0:
                lives -= 1
                startup_counter = 0
                powerup = False
                power_counter = 0
                pacman_x = 330  # Pac-man's starting position
                pacman_y = 655
                direction = 0
                direction_command = 0
                # ********************** GHOST VARIABLES **********************
                blinky_x, blinky_y, blinky_direction = 40 , 38 , 0
                inky_x , inky_y ,inky_direction = 300, 320 , 2
                pinky_x , pinky_y, pinky_direction  = 590 , 38 , 2
                clyde_x , clyde_y , clyde_direction = 345 , 320 , 2

                blinky_dead = False
                inky_dead = False
                pinky_dead = False
                clyde_dead = False
                eaten_ghost = [False, False, False, False]

            else:
                game_over = True
                moving = False
                startup_counter = 0




    if powerup and player_circle.colliderect(blinky.rect) and eaten_ghost[0] and not  blinky_dead:
        if lives > 0:
            lives -= 1
            startup_counter = 0
            powerup = False
            power_counter = 0
            pacman_x = 330  # Pac-man's starting position
            pacman_y = 655
            direction = 0
            direction_command = 0
            # ********************** GHOST VARIABLES **********************
            blinky_x, blinky_y, blinky_direction = 40, 38, 0
            inky_x, inky_y, inky_direction = 300, 320, 2
            pinky_x, pinky_y, pinky_direction = 590, 38, 2
            clyde_x, clyde_y, clyde_direction = 345, 320, 2

            blinky_dead = False
            inky_dead = False
            pinky_dead = False
            clyde_dead = False
            eaten_ghost = [False, False, False, False]
        else:
            game_over = True
            moving = False
            startup_counter = 0

    if powerup and player_circle.colliderect(inky.rect) and eaten_ghost[1] and not inky_dead:
        if lives > 0:
            lives -= 1
            startup_counter = 0
            powerup = False
            power_counter = 0
            pacman_x = 330  # Pac-man's starting position
            pacman_y = 655
            direction = 0
            direction_command = 0
            # ********************** GHOST VARIABLES **********************
            blinky_x, blinky_y, blinky_direction = 40, 38, 0
            inky_x, inky_y, inky_direction = 300, 320, 2
            pinky_x, pinky_y, pinky_direction = 590, 38, 2
            clyde_x, clyde_y, clyde_direction = 345, 320, 2

            blinky_dead = False
            inky_dead = False
            pinky_dead = False
            clyde_dead = False
            eaten_ghost = [False, False, False, False]

        else:
            game_over = True
            moving = False
            startup_counter = 0

    if powerup and player_circle.colliderect(pinky.rect) and eaten_ghost[2] and not pinky_dead:
        if lives > 0:
            lives -= 1
            startup_counter = 0
            powerup = False
            power_counter = 0
            pacman_x = 330  # Pac-man's starting position
            pacman_y = 655
            direction = 0
            direction_command = 0
            # ********************** GHOST VARIABLES **********************
            blinky_x, blinky_y, blinky_direction = 40, 38, 0
            inky_x, inky_y, inky_direction = 300, 320, 2
            pinky_x, pinky_y, pinky_direction = 590, 38, 2
            clyde_x, clyde_y, clyde_direction = 345, 320, 2

            blinky_dead = False
            inky_dead = False
            pinky_dead = False
            clyde_dead = False
            eaten_ghost = [False, False, False, False]

        else:
            game_over = True
            moving = False
            startup_counter = 0

    if powerup and player_circle.colliderect(clyde.rect) and eaten_ghost[3] and not clyde_dead:
        if lives > 0:
            lives -=   1
            startup_counter = 0
            powerup = False
            power_counter = 0
            pacman_x = 330  # Pac-man's starting position
            pacman_y = 655
            direction = 0
            direction_command = 0
            # ********************** GHOST VARIABLES **********************
            blinky_x, blinky_y, blinky_direction = 40, 38, 0
            inky_x, inky_y, inky_direction = 300, 320, 2
            pinky_x, pinky_y, pinky_direction = 590, 38, 2
            clyde_x, clyde_y, clyde_direction = 345, 320, 2

            blinky_dead = False
            inky_dead = False
            pinky_dead = False
            clyde_dead = False
            eaten_ghost = [False, False, False, False]

        else:
            game_over = True
            moving = False
            startup_counter = 0


    if powerup and  player_circle.colliderect(blinky.rect) and not blinky_dead and not eaten_ghost[0]:
       blinky_dead = True
       eaten_ghost[0] = True
       eat_ghost.play()
       score += (2 ** eaten_ghost.count(True)) * 100

    if powerup and  player_circle.colliderect(inky.rect) and not inky_dead and not eaten_ghost[1]:
        inky_dead = True
        eaten_ghost[1] = True
        eat_ghost.play()
        score += (2 ** eaten_ghost.count(True)) * 100

    if powerup and  player_circle.colliderect(pinky.rect) and not pinky_dead and not eaten_ghost[2]:
        pinky_dead = True
        eaten_ghost[2] = True
        eat_ghost.play()
        score += (2 ** eaten_ghost.count(True)) * 100

    if powerup and  player_circle.colliderect(clyde.rect) and not clyde_dead and not eaten_ghost[3]:
        clyde_dead = True
        eaten_ghost[3] = True
        eat_ghost.play()
        score += (2 ** eaten_ghost.count(True)) * 100



    #****************  EVENT HANDLER *******************

    for event in pygame.event.get():
        if event.type == pygame.QUIT:
            run = False

#****************ADJUSTING  PACMAN DIRECTION *************************************

        if event.type == pygame.KEYDOWN:
            if event.key == pygame.K_RIGHT:
                direction_command = 0
            if event.key == pygame.K_LEFT:
                direction_command = 1
            if event.key == pygame.K_UP:
                direction_command = 2
            if event.key == pygame.K_DOWN:
                direction_command = 3
            if event.key == pygame.K_SPACE and (game_over or victory):
                startup_counter = 0
                powerup = False
                power_counter = 0
                pacman_x = 330  # Pac-man's starting position
                pacman_y = 655
                direction = 0
                direction_command = 0
                # ********************** GHOST VARIABLES **********************
                blinky_x, blinky_y, blinky_direction = 40, 38, 0
                inky_x, inky_y, inky_direction = 300, 320, 2
                pinky_x, pinky_y, pinky_direction = 590, 38, 2
                clyde_x, clyde_y, clyde_direction = 345, 320, 2
                score = 0
                lives = 3

                level = copy.deepcopy(boards)

                game_over = False
                victory = False
                blinky_dead = False
                inky_dead = False
                pinky_dead = False
                clyde_dead = False
                eaten_ghost = [False, False, False, False]

        if event.type == pygame.KEYUP:
            if event.key == pygame.K_RIGHT and direction_command == 0:
                direction_command = direction
            if event.key == pygame.K_LEFT and direction_command == 1:
                direction_command = direction
            if event.key == pygame.K_UP and direction_command == 2:
                direction_command = direction
            if event.key == pygame.K_DOWN and direction_command == 3:
                direction_command = direction

    for i in range(4):
        if direction_command == i and turn_validation[i]:
            direction = i


        if pacman_x > 650:
            pacman_x = -25
        elif pacman_x < -25:
            pacman_x = 650

#********************  END *******************************
        if blinky.in_box and blinky_dead:
            blinky_dead = False

        if inky.in_box and inky_dead:
            inky_dead = False

        if pinky.in_box and pinky_dead:
            pinky_dead = False

        if clyde.in_box and clyde_dead:
            clyde_dead = False

    pygame.display.flip()
pygame.quit()


