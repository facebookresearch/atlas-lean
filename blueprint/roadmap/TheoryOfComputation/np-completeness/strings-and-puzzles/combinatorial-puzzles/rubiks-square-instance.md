# Rubiks Square Instance

An instance `(n, top, bottom, east, west, north, south, k)`: the side length `n`, the colours
(numbers below `6`) of the stickers, and the move budget `k`. Cubies are indexed by their column
`x` and row `y` in `Fin n`. `top[y][x]` and `bottom[y][x]` are the colours of the top (`+z`) and
bottom (`-z`) stickers of cubie `(x, y)`; `east[y]` is the `+x` side sticker of cubie
`(n - 1, y)`, `west[y]` the `-x` side sticker of cubie `(0, y)`, `north[x]` the `+y` side
sticker of cubie `(x, n - 1)` and `south[x]` the `-y` side sticker of cubie `(x, 0)`.
