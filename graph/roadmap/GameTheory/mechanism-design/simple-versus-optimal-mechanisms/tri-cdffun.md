# Tri CDFFun

`triCDFFun v r x = 1` if `v ≤ x` and `triG r x` otherwise. For a top value `v > 0` and a
scale `r > 0` it is the CDF of the triangular law with that top value and scale (`triLaw`):
`0` below `0`, `x / (x + r)` on `[0, v)` and `1` from `v` on.
