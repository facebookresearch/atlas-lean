# Flip Row

Flipping row `y₀` (the cubies with `y = y₀`): the `180°` rotation of the row about the
`y`-axis. The cubie at `(x, y₀)` moves to `(n - 1 - x, y₀)` (`Fin.rev x`), its top and bottom
stickers exchange, the `-x` and `+x` side stickers of the row exchange ends, and a boundary row
carries its `±y` side stickers along in reversed order.
