# Velocity probabilities: monotonicity and inverse-temperature limits

Let `A` be any real
matrix (in the transition matrix, the adjacency matrix of the nearest-neighbour graph), with
neighbour sets `N(i) = {l | 0 < A i l}`, let `c` be any real matrix (in the transition matrix, the
Pearson correlations of the velocities with the state-change vectors), and let
`P_v = velocityKernel A c σ` be the velocity kernel, which `transitionMatrix` weights by `1 - lam`:
`(P_v)_ij = exp (σ * c i j) / ∑ l ∈ N(i), exp (σ * c i l)` for `j ∈ N(i)`, and `0` otherwise. Let
`j` be a neighbour of the cell `i` (`0 < A i j`).
* If `σ > 0` and `i` has at least two neighbours, `(P_v)_ij` is strictly increasing in `c i j`,
  the other entries of `c` held fixed.
* If `j` is the only neighbour of `i`, then `(P_v)_ij = 1` for every `σ`.
* As `σ → ∞`, `(P_v)_ij` tends to `0` if `c i j < c i l` for some neighbour `l` of `i`, and to
  `1 / m` if `c i l ≤ c i j` for every neighbour `l` of `i`, where `m` is the number of neighbours
  `l` of `i` with `c i l = c i j`: the distribution concentrates on the neighbours of maximal
  correlation, uniformly.
* As `σ → 0⁺`, `(P_v)_ij` tends to `1 / |N(i)|`, its value under the uniform distribution on
  `N(i)`.

## Sources

- M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping", Nature Methods 19 (2022) 159–170, Methods, "Transforming correlations into transition probabilities", https://doi.org/10.1038/s41592-021-01346-6.
