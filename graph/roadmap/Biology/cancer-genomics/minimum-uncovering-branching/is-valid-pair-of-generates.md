# The edges of a generating tree are edges of the ancestry graph

If `T` generates a
frequency tensor `F`, then for every non-root vertex `v(x)` the edge `v_π(x) → v(x)`, labelled
`(D_π(x), D_x)` (with `D = {0, …, k - 1}` at the root), is an edge of `G_F`:
`f⁺_p(D_x) ≤ f⁺_p(D_π(x))` in every sample, the two pairs differ, and `D_x ⊊ D_π(x)` when the
characters agree.

## Sources

- arXiv:1604.02605, Section 3.2, proof of Theorem 2 (Supplementary Section A.3).
