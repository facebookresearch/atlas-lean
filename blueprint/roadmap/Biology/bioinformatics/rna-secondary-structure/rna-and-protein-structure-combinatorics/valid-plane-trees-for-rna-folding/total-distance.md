# Total distance to the root

For an edge set `S`,
`totalDistance S = ∑_{(i, j) ∈ S} #{(a, b) ∈ S | a ≤ i ∧ j ≤ b}`. Lean convention: the
source's `d_T = ∑_{v ∈ T} dist(v, v₀)` is written over edges, the term of `e(i, j)` counting
the edges `e(a, b)` with `a ≤ i` and `j ≤ b`, read as the edges on the path from the root
`v₀` to the lower vertex of `e(i, j)`; the root itself adds `0`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of Corollary 3.10 and Corollary 3.11.
