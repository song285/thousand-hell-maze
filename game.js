(function () {
  "use strict";

  var TOTAL_LEVELS = 1000;
  var STORAGE_KEY = "thousand-hell-maze-save-v1";
  var NORTH = 1;
  var EAST = 2;
  var SOUTH = 4;
  var WEST = 8;
  var DIRECTIONS = [
    { name: "up", bit: NORTH, opposite: SOUTH, dx: 0, dy: -1 },
    { name: "right", bit: EAST, opposite: WEST, dx: 1, dy: 0 },
    { name: "down", bit: SOUTH, opposite: NORTH, dx: 0, dy: 1 },
    { name: "left", bit: WEST, opposite: EAST, dx: -1, dy: 0 },
  ];
  var DIRECTION_BY_NAME = DIRECTIONS.reduce(function (map, dir) {
    map[dir.name] = dir;
    return map;
  }, {});

  var canvas = document.getElementById("gameCanvas");
  var ctx = canvas.getContext("2d");
  var levelLabel = document.getElementById("levelLabel");
  var sizeLabel = document.getElementById("sizeLabel");
  var difficultyLabel = document.getElementById("difficultyLabel");
  var stepsLabel = document.getElementById("stepsLabel");
  var deathsLabel = document.getElementById("deathsLabel");
  var restartBtn = document.getElementById("restartBtn");
  var newGameBtn = document.getElementById("newGameBtn");
  var toast = document.getElementById("toast");

  var state = {
    level: loadSavedLevel(),
    steps: 0,
    deaths: 0,
    player: { x: 0, y: 0 },
    maze: null,
    config: null,
    monsters: [],
    lastMonsterMove: 0,
    canvasWidth: 1,
    canvasHeight: 1,
    dpr: 1,
    cellSize: 24,
    cameraX: 0,
    cameraY: 0,
    toastTimer: 0,
    bumpUntil: 0,
    resetFlashUntil: 0,
    won: false,
  };

  function loadSavedLevel() {
    try {
      var raw = localStorage.getItem(STORAGE_KEY);
      var parsed = raw ? JSON.parse(raw) : null;
      var savedLevel = parsed && Number(parsed.level);
      if (savedLevel >= 1 && savedLevel <= TOTAL_LEVELS) {
        return Math.floor(savedLevel);
      }
    } catch (error) {
      return 1;
    }
    return 1;
  }

  function saveProgress() {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify({ level: state.level }));
    } catch (error) {
      return;
    }
  }

  function mulberry32(seed) {
    var value = seed >>> 0;
    return function () {
      value += 0x6d2b79f5;
      var t = value;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function seedForLevel(level) {
    var seed = 0x9e3779b9 ^ Math.imul(level, 0x85ebca6b);
    seed ^= seed >>> 16;
    seed = Math.imul(seed, 0xc2b2ae35);
    seed ^= seed >>> 13;
    return seed >>> 0;
  }

  function levelConfig(level) {
    if (level === 1) {
      return {
        cols: 20,
        rows: 20,
        difficulty: 1,
        monsterCount: 1,
        monsterInterval: 680,
        vision: 999,
        hunterRatio: 0,
        huntRange: 0,
        corridorBias: 0.76,
      };
    }

    var late = level - 2;
    var difficulty = Math.pow(1.018, level - 1);
    var growth = Math.floor(Math.pow(late, 0.66) * 2.25);
    var size = Math.min(220, 50 + growth);
    var monsterCount = Math.min(
      260,
      Math.floor(5 + Math.pow(level - 1, 0.72) * 1.25 + Math.log(difficulty + 1) * 1.45),
    );
    var monsterInterval = Math.max(125, Math.floor(540 - Math.log(difficulty + 1) * 24));
    var vision = Math.max(3, Math.floor(8 - Math.log10(difficulty + 1) * 0.75));
    var hunterRatio = Math.min(0.46, 0.06 + Math.log2(level) / 40);
    var huntRange = Math.min(18, 5 + Math.floor(Math.log2(level)));
    var corridorBias = Math.max(0.36, 0.74 - Math.log10(level) * 0.11);

    return {
      cols: size,
      rows: size,
      difficulty: difficulty,
      monsterCount: monsterCount,
      monsterInterval: monsterInterval,
      vision: vision,
      hunterRatio: hunterRatio,
      huntRange: huntRange,
      corridorBias: corridorBias,
    };
  }

  function generateMaze(config, rng) {
    var cols = config.cols;
    var rows = config.rows;
    var total = cols * rows;
    var cells = new Uint8Array(total);
    var visited = new Uint8Array(total);
    var active = [0];
    visited[0] = 1;
    var visitedCount = 1;

    while (visitedCount < total && active.length) {
      var activeIndex =
        rng() < config.corridorBias ? active.length - 1 : Math.floor(rng() * active.length);
      var index = active[activeIndex];
      var x = index % cols;
      var y = Math.floor(index / cols);
      var choices = [];

      for (var i = 0; i < DIRECTIONS.length; i += 1) {
        var dir = DIRECTIONS[i];
        var nx = x + dir.dx;
        var ny = y + dir.dy;
        if (nx >= 0 && nx < cols && ny >= 0 && ny < rows) {
          var nextIndex = ny * cols + nx;
          if (!visited[nextIndex]) {
            choices.push({ dir: dir, index: nextIndex });
          }
        }
      }

      if (choices.length) {
        var picked = choices[Math.floor(rng() * choices.length)];
        cells[index] |= picked.dir.bit;
        cells[picked.index] |= picked.dir.opposite;
        visited[picked.index] = 1;
        active.push(picked.index);
        visitedCount += 1;
      } else {
        active[activeIndex] = active[active.length - 1];
        active.pop();
      }
    }

    var maze = { cols: cols, rows: rows, cells: cells, solution: null, solutionSet: null };
    maze.solution = solvePath(maze);
    maze.solutionSet = makeSolutionSet(maze.solution, total);
    return maze;
  }

  function solvePath(maze) {
    var total = maze.cols * maze.rows;
    var target = total - 1;
    var previous = new Int32Array(total);
    var queue = new Int32Array(total);
    var head = 0;
    var tail = 0;
    previous.fill(-1);
    previous[0] = -2;
    queue[tail] = 0;
    tail += 1;

    while (head < tail) {
      var index = queue[head];
      head += 1;
      if (index === target) {
        break;
      }

      var x = index % maze.cols;
      var y = Math.floor(index / maze.cols);
      var openings = maze.cells[index];
      for (var i = 0; i < DIRECTIONS.length; i += 1) {
        var dir = DIRECTIONS[i];
        if (!(openings & dir.bit)) {
          continue;
        }
        var nx = x + dir.dx;
        var ny = y + dir.dy;
        var nextIndex = ny * maze.cols + nx;
        if (previous[nextIndex] === -1) {
          previous[nextIndex] = index;
          queue[tail] = nextIndex;
          tail += 1;
        }
      }
    }

    var path = [];
    var cursor = target;
    while (cursor >= 0) {
      path.push(cursor);
      if (cursor === 0) {
        break;
      }
      cursor = previous[cursor];
    }
    path.reverse();
    return path;
  }

  function makeSolutionSet(path, total) {
    var set = new Uint8Array(total);
    for (var i = 0; i < path.length; i += 1) {
      set[path[i]] = 1;
    }
    return set;
  }

  function countOpenings(mask) {
    var count = 0;
    if (mask & NORTH) count += 1;
    if (mask & EAST) count += 1;
    if (mask & SOUTH) count += 1;
    if (mask & WEST) count += 1;
    return count;
  }

  function placeMonsters(maze, config, rng) {
    var total = maze.cols * maze.rows;
    var candidates = [];
    var backup = [];
    var nearPath = [];
    var startGuard = Math.max(10, Math.floor(maze.solution.length * 0.12));
    var exitGuardIndex = Math.max(0, maze.solution.length - Math.max(8, Math.floor(maze.solution.length * 0.05)));
    var guarded = new Uint8Array(total);

    for (var i = 0; i < startGuard && i < maze.solution.length; i += 1) {
      guarded[maze.solution[i]] = 1;
    }
    for (var j = exitGuardIndex; j < maze.solution.length; j += 1) {
      guarded[maze.solution[j]] = 1;
    }

    for (var index = 0; index < total; index += 1) {
      if (guarded[index]) {
        continue;
      }
      var onSolution = maze.solutionSet[index] === 1;
      var openings = countOpenings(maze.cells[index]);
      if (!onSolution && openings <= 1) {
        candidates.push(index);
      } else if (!onSolution) {
        backup.push(index);
      } else if (index !== 0 && index !== total - 1) {
        nearPath.push(index);
      }
    }

    shuffle(candidates, rng);
    shuffle(backup, rng);
    shuffle(nearPath, rng);

    var monsters = [];
    var used = new Uint8Array(total);
    for (var m = 0; m < config.monsterCount; m += 1) {
      var pool = candidates.length ? candidates : backup.length ? backup : nearPath;
      if (!pool.length) {
        break;
      }

      var cell = pool.pop();
      while (pool.length && used[cell]) {
        cell = pool.pop();
      }
      if (used[cell]) {
        continue;
      }
      used[cell] = 1;
      monsters.push({
        x: cell % maze.cols,
        y: Math.floor(cell / maze.cols),
        kind: rng() < config.hunterRatio ? "hunter" : "wanderer",
        phase: rng() * Math.PI * 2,
      });
    }

    return monsters;
  }

  function shuffle(items, rng) {
    for (var i = items.length - 1; i > 0; i -= 1) {
      var j = Math.floor(rng() * (i + 1));
      var temp = items[i];
      items[i] = items[j];
      items[j] = temp;
    }
  }

  function startLevel(level, keepCounters) {
    state.level = Math.max(1, Math.min(TOTAL_LEVELS, level));
    state.config = levelConfig(state.level);
    var rng = mulberry32(seedForLevel(state.level));
    state.maze = generateMaze(state.config, rng);
    state.monsters = placeMonsters(state.maze, state.config, rng);
    state.player.x = 0;
    state.player.y = 0;
    state.lastMonsterMove = 0;
    state.bumpUntil = 0;
    state.resetFlashUntil = 0;
    state.won = false;
    if (!keepCounters) {
      state.steps = 0;
      state.deaths = 0;
    }
    saveProgress();
    updateHud();
    showToast("第 " + state.level + " 关");
    render();
  }

  function resetToStart() {
    state.player.x = 0;
    state.player.y = 0;
    state.deaths += 1;
    state.resetFlashUntil = performance.now() + 280;
    var rng = mulberry32(seedForLevel(state.level) ^ 0xa53a9a31 ^ state.deaths);
    state.monsters = placeMonsters(state.maze, state.config, rng);
    updateHud();
    showToast("回到起点");
  }

  function tryMove(dir) {
    if (state.won || !state.maze) {
      return;
    }

    var index = state.player.y * state.maze.cols + state.player.x;
    if (!(state.maze.cells[index] & dir.bit)) {
      state.bumpUntil = performance.now() + 95;
      return;
    }

    state.player.x += dir.dx;
    state.player.y += dir.dy;
    state.steps += 1;
    updateHud();

    if (isMonsterAt(state.player.x, state.player.y)) {
      resetToStart();
      return;
    }

    if (state.player.x === state.maze.cols - 1 && state.player.y === state.maze.rows - 1) {
      completeLevel();
    }
  }

  function completeLevel() {
    if (state.level >= TOTAL_LEVELS) {
      state.won = true;
      showToast("1000 关完成");
      return;
    }

    state.level += 1;
    state.steps = 0;
    state.deaths = 0;
    startLevel(state.level, true);
  }

  function isMonsterAt(x, y) {
    for (var i = 0; i < state.monsters.length; i += 1) {
      var monster = state.monsters[i];
      if (monster.x === x && monster.y === y) {
        return true;
      }
    }
    return false;
  }

  function moveMonsters(now) {
    if (!state.maze || state.won || now - state.lastMonsterMove < state.config.monsterInterval) {
      return;
    }
    state.lastMonsterMove = now;

    for (var i = 0; i < state.monsters.length; i += 1) {
      var monster = state.monsters[i];
      var index = monster.y * state.maze.cols + monster.x;
      var choices = getOpenDirections(state.maze, index);
      if (!choices.length) {
        continue;
      }

      var chosen = choices[Math.floor(Math.random() * choices.length)];
      if (monster.kind === "hunter") {
        var distance = Math.abs(monster.x - state.player.x) + Math.abs(monster.y - state.player.y);
        if (distance <= state.config.huntRange) {
          choices.sort(function (a, b) {
            var da =
              Math.abs(monster.x + a.dx - state.player.x) +
              Math.abs(monster.y + a.dy - state.player.y);
            var db =
              Math.abs(monster.x + b.dx - state.player.x) +
              Math.abs(monster.y + b.dy - state.player.y);
            return da - db;
          });
          chosen = choices[Math.random() < 0.78 ? 0 : Math.floor(Math.random() * choices.length)];
        }
      }

      monster.x += chosen.dx;
      monster.y += chosen.dy;
      monster.phase += 0.45;
    }

    if (isMonsterAt(state.player.x, state.player.y)) {
      resetToStart();
    }
  }

  function getOpenDirections(maze, index) {
    var mask = maze.cells[index];
    var result = [];
    for (var i = 0; i < DIRECTIONS.length; i += 1) {
      var dir = DIRECTIONS[i];
      if (mask & dir.bit) {
        result.push(dir);
      }
    }
    return result;
  }

  function updateHud() {
    levelLabel.textContent = "第 " + state.level + " / " + TOTAL_LEVELS + " 关";
    sizeLabel.textContent = state.config.cols + "x" + state.config.rows;
    difficultyLabel.textContent = formatDifficulty(state.config.difficulty);
    stepsLabel.textContent = String(state.steps);
    deathsLabel.textContent = String(state.deaths);
  }

  function formatDifficulty(value) {
    if (value < 10) {
      return value.toFixed(2);
    }
    if (value < 1000) {
      return value.toFixed(1);
    }
    if (value < 100000) {
      return Math.round(value).toLocaleString("zh-CN");
    }
    var power = Math.floor(Math.log10(value));
    var mantissa = value / Math.pow(10, power);
    return mantissa.toFixed(2) + "e" + power;
  }

  function showToast(message) {
    toast.textContent = message;
    toast.classList.add("is-visible");
    clearTimeout(state.toastTimer);
    state.toastTimer = setTimeout(function () {
      toast.classList.remove("is-visible");
    }, 1050);
  }

  function resizeCanvas() {
    var rect = canvas.getBoundingClientRect();
    state.dpr = Math.max(1, Math.min(2, window.devicePixelRatio || 1));
    state.canvasWidth = Math.max(1, Math.floor(rect.width));
    state.canvasHeight = Math.max(1, Math.floor(rect.height));
    canvas.width = Math.floor(state.canvasWidth * state.dpr);
    canvas.height = Math.floor(state.canvasHeight * state.dpr);
    ctx.setTransform(state.dpr, 0, 0, state.dpr, 0, 0);
    render();
  }

  function computeCamera() {
    var maze = state.maze;
    if (!maze) {
      return;
    }

    if (state.level === 1) {
      state.cellSize = Math.max(
        12,
        Math.floor(Math.min(state.canvasWidth / (maze.cols + 1), state.canvasHeight / (maze.rows + 1))),
      );
      var mapWidth = maze.cols * state.cellSize;
      var mapHeight = maze.rows * state.cellSize;
      state.cameraX = -Math.max(0, (state.canvasWidth - mapWidth) / 2) / state.cellSize;
      state.cameraY = -Math.max(0, (state.canvasHeight - mapHeight) / 2) / state.cellSize;
      return;
    }

    state.cellSize = state.canvasWidth < 720 ? 20 : 24;
    var visibleCols = state.canvasWidth / state.cellSize;
    var visibleRows = state.canvasHeight / state.cellSize;
    state.cameraX = clamp(state.player.x + 0.5 - visibleCols / 2, 0, Math.max(0, maze.cols - visibleCols));
    state.cameraY = clamp(state.player.y + 0.5 - visibleRows / 2, 0, Math.max(0, maze.rows - visibleRows));
  }

  function clamp(value, min, max) {
    return Math.min(max, Math.max(min, value));
  }

  function render() {
    if (!ctx || !state.maze) {
      return;
    }

    computeCamera();
    var now = performance.now();
    var maze = state.maze;
    var cell = state.cellSize;
    var offsetX = -state.cameraX * cell;
    var offsetY = -state.cameraY * cell;
    var startX = Math.max(0, Math.floor(state.cameraX) - 2);
    var startY = Math.max(0, Math.floor(state.cameraY) - 2);
    var endX = Math.min(maze.cols - 1, Math.ceil(state.cameraX + state.canvasWidth / cell) + 2);
    var endY = Math.min(maze.rows - 1, Math.ceil(state.cameraY + state.canvasHeight / cell) + 2);

    ctx.clearRect(0, 0, state.canvasWidth, state.canvasHeight);
    drawBackground(now);
    drawCells(maze, cell, offsetX, offsetY, startX, startY, endX, endY);
    drawExit(maze.cols - 1, maze.rows - 1, cell, offsetX, offsetY, now);
    drawMonsters(cell, offsetX, offsetY, now);
    drawHero(state.player.x, state.player.y, cell, offsetX, offsetY, now);
    drawFog(maze, cell, offsetX, offsetY, startX, startY, endX, endY);
    drawCompass(cell, offsetX, offsetY);

    if (now < state.bumpUntil) {
      ctx.fillStyle = "rgba(244, 201, 93, 0.08)";
      ctx.fillRect(0, 0, state.canvasWidth, state.canvasHeight);
    }

    if (now < state.resetFlashUntil) {
      ctx.fillStyle = "rgba(255, 75, 105, 0.16)";
      ctx.fillRect(0, 0, state.canvasWidth, state.canvasHeight);
    }
  }

  function drawBackground(now) {
    var grd = ctx.createLinearGradient(0, 0, state.canvasWidth, state.canvasHeight);
    grd.addColorStop(0, "#12161d");
    grd.addColorStop(0.48, "#171a20");
    grd.addColorStop(1, "#0d1015");
    ctx.fillStyle = grd;
    ctx.fillRect(0, 0, state.canvasWidth, state.canvasHeight);

    ctx.globalAlpha = 0.1;
    ctx.fillStyle = "#5ce1b6";
    ctx.beginPath();
    ctx.arc(
      state.canvasWidth * 0.16 + Math.sin(now / 2600) * 12,
      state.canvasHeight * 0.14,
      Math.max(80, state.canvasWidth * 0.16),
      0,
      Math.PI * 2,
    );
    ctx.fill();
    ctx.globalAlpha = 1;
  }

  function drawCells(maze, cell, offsetX, offsetY, startX, startY, endX, endY) {
    ctx.lineCap = "round";
    ctx.lineJoin = "round";

    for (var y = startY; y <= endY; y += 1) {
      for (var x = startX; x <= endX; x += 1) {
        var px = offsetX + x * cell;
        var py = offsetY + y * cell;
        var shade = (x + y) % 2 === 0 ? "rgba(255,255,255,0.028)" : "rgba(255,255,255,0.018)";
        ctx.fillStyle = shade;
        ctx.fillRect(px, py, cell, cell);
      }
    }

    ctx.strokeStyle = "rgba(238, 244, 229, 0.78)";
    ctx.lineWidth = Math.max(1.5, Math.floor(cell * 0.09));
    ctx.beginPath();
    for (var wallY = startY; wallY <= endY; wallY += 1) {
      for (var wallX = startX; wallX <= endX; wallX += 1) {
        var index = wallY * maze.cols + wallX;
        var mask = maze.cells[index];
        var x0 = offsetX + wallX * cell;
        var y0 = offsetY + wallY * cell;
        var x1 = x0 + cell;
        var y1 = y0 + cell;

        if (!(mask & NORTH)) {
          ctx.moveTo(x0, y0);
          ctx.lineTo(x1, y0);
        }
        if (!(mask & WEST)) {
          ctx.moveTo(x0, y0);
          ctx.lineTo(x0, y1);
        }
        if (wallY === maze.rows - 1 && !(mask & SOUTH)) {
          ctx.moveTo(x0, y1);
          ctx.lineTo(x1, y1);
        }
        if (wallX === maze.cols - 1 && !(mask & EAST)) {
          ctx.moveTo(x1, y0);
          ctx.lineTo(x1, y1);
        }
      }
    }
    ctx.stroke();
  }

  function drawHero(x, y, cell, offsetX, offsetY, now) {
    var cx = offsetX + (x + 0.5) * cell;
    var cy = offsetY + (y + 0.52) * cell + Math.sin(now / 210) * cell * 0.035;
    var radius = cell * 0.31;

    ctx.save();
    ctx.translate(cx, cy);
    ctx.shadowColor = "rgba(92, 225, 182, 0.75)";
    ctx.shadowBlur = cell * 0.42;
    ctx.fillStyle = "#5ce1b6";
    ctx.beginPath();
    ctx.arc(0, 0, radius, 0, Math.PI * 2);
    ctx.fill();

    ctx.shadowBlur = 0;
    ctx.fillStyle = "#f4c95d";
    ctx.beginPath();
    ctx.moveTo(-radius * 0.55, -radius * 0.58);
    ctx.lineTo(0, -radius * 1.28);
    ctx.lineTo(radius * 0.55, -radius * 0.58);
    ctx.closePath();
    ctx.fill();

    ctx.fillStyle = "#101217";
    ctx.beginPath();
    ctx.arc(-radius * 0.32, -radius * 0.08, radius * 0.1, 0, Math.PI * 2);
    ctx.arc(radius * 0.32, -radius * 0.08, radius * 0.1, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = "#101217";
    ctx.lineWidth = Math.max(1, cell * 0.045);
    ctx.beginPath();
    ctx.arc(0, radius * 0.05, radius * 0.34, 0.2, Math.PI - 0.2);
    ctx.stroke();
    ctx.restore();
  }

  function drawExit(x, y, cell, offsetX, offsetY, now) {
    if (!isNearVisible(x, y)) {
      return;
    }
    var cx = offsetX + (x + 0.5) * cell;
    var cy = offsetY + (y + 0.52) * cell;
    var pulse = 1 + Math.sin(now / 240) * 0.06;

    ctx.save();
    ctx.translate(cx, cy);
    ctx.scale(pulse, pulse);
    ctx.shadowColor = "rgba(112, 167, 255, 0.8)";
    ctx.shadowBlur = cell * 0.5;
    ctx.fillStyle = "#70a7ff";
    roundRect(-cell * 0.27, -cell * 0.36, cell * 0.54, cell * 0.72, cell * 0.14);
    ctx.fill();
    ctx.shadowBlur = 0;
    ctx.fillStyle = "#101217";
    roundRect(-cell * 0.13, -cell * 0.18, cell * 0.26, cell * 0.36, cell * 0.08);
    ctx.fill();
    ctx.fillStyle = "#f4c95d";
    ctx.beginPath();
    ctx.arc(cell * 0.14, 0, cell * 0.035, 0, Math.PI * 2);
    ctx.fill();
    ctx.restore();
  }

  function drawMonsters(cell, offsetX, offsetY, now) {
    for (var i = 0; i < state.monsters.length; i += 1) {
      var monster = state.monsters[i];
      if (!isNearVisible(monster.x, monster.y)) {
        continue;
      }
      var cx = offsetX + (monster.x + 0.5) * cell;
      var cy = offsetY + (monster.y + 0.5) * cell;
      var radius = cell * (monster.kind === "hunter" ? 0.32 : 0.28);
      var wobble = Math.sin(now / 180 + monster.phase) * cell * 0.035;

      ctx.save();
      ctx.translate(cx, cy + wobble);
      ctx.shadowColor = monster.kind === "hunter" ? "rgba(255, 107, 138, 0.65)" : "rgba(244, 201, 93, 0.45)";
      ctx.shadowBlur = cell * 0.28;
      ctx.fillStyle = monster.kind === "hunter" ? "#ff6b8a" : "#f4c95d";
      ctx.beginPath();
      for (var p = 0; p < 10; p += 1) {
        var angle = -Math.PI / 2 + (p / 10) * Math.PI * 2;
        var r = p % 2 === 0 ? radius * 1.05 : radius * 0.72;
        var px = Math.cos(angle) * r;
        var py = Math.sin(angle) * r;
        if (p === 0) {
          ctx.moveTo(px, py);
        } else {
          ctx.lineTo(px, py);
        }
      }
      ctx.closePath();
      ctx.fill();
      ctx.shadowBlur = 0;
      ctx.fillStyle = "#101217";
      ctx.beginPath();
      ctx.arc(-radius * 0.26, -radius * 0.05, radius * 0.1, 0, Math.PI * 2);
      ctx.arc(radius * 0.26, -radius * 0.05, radius * 0.1, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();
    }
  }

  function drawFog(maze, cell, offsetX, offsetY, startX, startY, endX, endY) {
    if (state.config.vision > 100) {
      return;
    }

    var vision = state.config.vision;
    for (var y = startY; y <= endY; y += 1) {
      for (var x = startX; x <= endX; x += 1) {
        var dist = Math.abs(x - state.player.x) + Math.abs(y - state.player.y);
        if (dist <= vision) {
          continue;
        }
        var alpha = clamp((dist - vision) / 4, 0.22, 0.9);
        ctx.fillStyle = "rgba(5, 7, 10, " + alpha + ")";
        ctx.fillRect(offsetX + x * cell - 1, offsetY + y * cell - 1, cell + 2, cell + 2);
      }
    }

    var grd = ctx.createRadialGradient(
      offsetX + (state.player.x + 0.5) * cell,
      offsetY + (state.player.y + 0.5) * cell,
      cell * vision * 0.55,
      offsetX + (state.player.x + 0.5) * cell,
      offsetY + (state.player.y + 0.5) * cell,
      cell * (vision + 3),
    );
    grd.addColorStop(0, "rgba(0,0,0,0)");
    grd.addColorStop(1, "rgba(0,0,0,0.36)");
    ctx.fillStyle = grd;
    ctx.fillRect(0, 0, state.canvasWidth, state.canvasHeight);
  }

  function drawCompass(cell, offsetX, offsetY) {
    if (state.level === 1) {
      return;
    }
    var exitX = offsetX + (state.maze.cols - 0.5) * cell;
    var exitY = offsetY + (state.maze.rows - 0.5) * cell;
    if (exitX > 0 && exitX < state.canvasWidth && exitY > 0 && exitY < state.canvasHeight) {
      return;
    }
    var centerX = state.canvasWidth - 28;
    var centerY = 28;
    var angle = Math.atan2(state.maze.rows - 1 - state.player.y, state.maze.cols - 1 - state.player.x);

    ctx.save();
    ctx.translate(centerX, centerY);
    ctx.rotate(angle);
    ctx.fillStyle = "rgba(112, 167, 255, 0.88)";
    ctx.beginPath();
    ctx.moveTo(12, 0);
    ctx.lineTo(-8, -7);
    ctx.lineTo(-4, 0);
    ctx.lineTo(-8, 7);
    ctx.closePath();
    ctx.fill();
    ctx.restore();
  }

  function isNearVisible(x, y) {
    if (state.config.vision > 100) {
      return true;
    }
    return Math.abs(x - state.player.x) + Math.abs(y - state.player.y) <= state.config.vision + 2;
  }

  function roundRect(x, y, width, height, radius) {
    var r = Math.min(radius, width / 2, height / 2);
    ctx.beginPath();
    ctx.moveTo(x + r, y);
    ctx.lineTo(x + width - r, y);
    ctx.quadraticCurveTo(x + width, y, x + width, y + r);
    ctx.lineTo(x + width, y + height - r);
    ctx.quadraticCurveTo(x + width, y + height, x + width - r, y + height);
    ctx.lineTo(x + r, y + height);
    ctx.quadraticCurveTo(x, y + height, x, y + height - r);
    ctx.lineTo(x, y + r);
    ctx.quadraticCurveTo(x, y, x + r, y);
  }

  function gameLoop(now) {
    moveMonsters(now);
    render();
    requestAnimationFrame(gameLoop);
  }

  function bindControls() {
    window.addEventListener("keydown", function (event) {
      var key = event.key.toLowerCase();
      var dir = null;
      if (key === "arrowup" || key === "w") dir = DIRECTION_BY_NAME.up;
      if (key === "arrowright" || key === "d") dir = DIRECTION_BY_NAME.right;
      if (key === "arrowdown" || key === "s") dir = DIRECTION_BY_NAME.down;
      if (key === "arrowleft" || key === "a") dir = DIRECTION_BY_NAME.left;
      if (!dir) {
        return;
      }
      event.preventDefault();
      tryMove(dir);
    });

    var repeatTimer = 0;
    var heldButton = null;
    var stopHolding = function () {
      if (repeatTimer) {
        clearInterval(repeatTimer);
        repeatTimer = 0;
      }
      if (heldButton) {
        heldButton.classList.remove("is-held");
        heldButton = null;
      }
    };

    document.querySelectorAll(".pad-button").forEach(function (button) {
      button.addEventListener("pointerdown", function (event) {
        event.preventDefault();
        stopHolding();
        var dir = DIRECTION_BY_NAME[button.dataset.dir];
        if (!dir) {
          return;
        }
        heldButton = button;
        heldButton.classList.add("is-held");
        tryMove(dir);
        repeatTimer = setInterval(function () {
          tryMove(dir);
        }, 145);
        button.setPointerCapture(event.pointerId);
      });
      button.addEventListener("pointerup", stopHolding);
      button.addEventListener("pointercancel", stopHolding);
      button.addEventListener("pointerleave", stopHolding);
    });

    restartBtn.addEventListener("click", function () {
      state.steps = 0;
      state.deaths = 0;
      startLevel(state.level, true);
    });

    newGameBtn.addEventListener("click", function () {
      if (window.confirm("从第一关重新开始？")) {
        state.steps = 0;
        state.deaths = 0;
        startLevel(1, true);
      }
    });

    window.addEventListener("resize", resizeCanvas);
    canvas.addEventListener("pointerdown", function () {
      canvas.focus();
    });
  }

  bindControls();
  resizeCanvas();
  startLevel(state.level, false);
  requestAnimationFrame(gameLoop);
})();
