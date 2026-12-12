# Grid cells of a nondecreasing grid

The cell `cell x t` of the time `t` is the number of
grid points `x i < t`. If the grid points `x 0 ≤ ⋯ ≤ x (M - 1)` are nondecreasing, the time `t` lies
in the cell `k` exactly when the grid point `x (k - 1)` before the cell is below `t` (for `k > 0`)
and the grid point `x k` is at least `t` (for `k < M`). So, for `M ≥ 1`, the cell `0` is `t ≤ x 0`,
the cell `k` with `0 < k < M` is `x (k - 1) < t ≤ x k`, and the cell `M` is `t > x (M - 1)`; for
`M = 0`, every time lies in the cell `0`.
