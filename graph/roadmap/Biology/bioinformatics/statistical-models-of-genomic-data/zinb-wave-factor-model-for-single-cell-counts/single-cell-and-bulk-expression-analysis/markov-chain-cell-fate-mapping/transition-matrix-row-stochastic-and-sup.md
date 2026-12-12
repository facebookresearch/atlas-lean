# The velocity-directed transition matrix is stochastic, with the graph as support

Let
`P = transitionMatrix x v A σ lam` be the velocity-directed transition matrix of cells with
expression profiles `x i` and RNA velocity vectors `v i` in `γ → ℝ`, on the nearest-neighbour graph
with adjacency matrix `A`, for an inverse temperature `σ` and a weight `lam`:
`P = (1 - lam) • P_v + lam • P_s`, where `P_v` has `(i, j)` entry
`exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j` and `0` otherwise, with
`c i j` the Pearson correlation of `v i` with `x j - x i`, and `P_s` has `(i, j)` entry
`A i j / ∑ l, A i l`. If `A ≥ 0`, every cell `i` has a neighbour (`0 < A i j` for some `j`) and
`0 ≤ lam ≤ 1`, then for all `x`, `v` and real `σ` the matrix `P` is row-stochastic
(`Matrix.rowStochastic`: its entries are nonnegative and each of its rows sums to `1`), and
`0 < P i j` iff `0 < A i j`: its support is the edge set of the nearest-neighbour graph.

## Sources

- M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping", Nature Methods 19 (2022) 159–170, Methods, "Transforming correlations into transition probabilities" and "Emphasizing transcriptomic similarity", https://doi.org/10.1038/s41592-021-01346-6.
