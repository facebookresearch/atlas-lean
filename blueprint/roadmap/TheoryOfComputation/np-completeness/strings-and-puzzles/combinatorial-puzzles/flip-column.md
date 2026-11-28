# Flip Column

Flipping column `x₀` (the cubies with `x = x₀`): the `180°` rotation of the column about the
`x`-axis. The cubie at `(x₀, y)` moves to `(x₀, n - 1 - y)` (`Fin.rev y`), its top and bottom
stickers exchange, the `-y` and `+y` side stickers of the column exchange ends, and a boundary
column carries its `±x` side stickers along in reversed order.
