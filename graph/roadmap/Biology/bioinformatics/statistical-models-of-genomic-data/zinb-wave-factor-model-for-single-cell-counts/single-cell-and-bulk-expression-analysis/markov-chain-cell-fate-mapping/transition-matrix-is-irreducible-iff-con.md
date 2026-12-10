# The velocity-directed chain is irreducible iff the graph is connected

Let
`P = transitionMatrix x v A σ lam` be the velocity-directed transition matrix of cells with
expression profiles `x i` and RNA velocity vectors `v i` in `γ → ℝ`, on the nearest-neighbour graph
with adjacency matrix `A`, for an inverse temperature `σ` and a weight `lam`:
`P = (1 - lam) • P_v + lam • P_s`, where `P_v` has `(i, j)` entry
`exp (σ * c i j) / ∑ l with 0 < A i l, exp (σ * c i l)` when `0 < A i j` and `0` otherwise, with
`c i j` the Pearson correlation of `v i` with `x j - x i`, and `P_s` has `(i, j)` entry
`A i j / ∑ l, A i l`. Let `A ≥ 0` be symmetric, with a neighbour for every cell (`0 < A i j` for
some `j`), let `0 ≤ lam ≤ 1`, and let `G` be the simple graph on the cells in which distinct `i`
and `j` are adjacent iff `0 < A i j`. For a nonempty set of cells and all `x`, `v` and real `σ`:
* `P` is irreducible (`Matrix.IsIrreducible`: nonnegative, with a path of positive length through
  positive entries from every cell to every cell) iff `G` is connected;
* for every connected component `C` of `G` and every cell `i` of `C`, a cell `j` lies in `C` iff
  `i` and `j` communicate, that is `0 < (P ^ k) i j` and `0 < (P ^ l) j i` for some `k l : ℕ`;
  and every cell `j` with `0 < (P ^ k) i j` for some `k` lies in `C`. So each component is a
  closed communicating class.

## Sources

- M. Lange, V. Bergen, M. Klein, et al., "CellRank for directed single-cell fate mapping", Nature Methods 19 (2022) 159–170, Methods, "Handling reducible Markov chains", https://doi.org/10.1038/s41592-021-01346-6.
