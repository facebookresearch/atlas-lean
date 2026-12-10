# Gap

Gap along `(vv, dir)` at index `i`: `cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))` (forward
residual capacity) if `dir i = true`, and `f (vv (i + 1)) (vv i)` (backward flow) if
`dir i = false`.
