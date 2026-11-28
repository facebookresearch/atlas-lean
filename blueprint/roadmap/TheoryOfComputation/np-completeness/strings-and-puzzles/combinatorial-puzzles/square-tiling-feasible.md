# Square Tiling Feasible

An `N × N` tiling: every position `(x, y)` with `x, y < N` gets a tile of `T`; the right
color of `f x y` equals the left color of `f (x + 1) y`, and the bottom color of `f x y`
equals the top color of `f x (y + 1)`, whenever both positions are in the square.
