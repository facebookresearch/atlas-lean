# Grid-regular matrices

A nonnegative matrix `A` is grid-regular with
parameters `k, l, ε` if `‖A‖_{U(k,l)} ≤ (1 + ε) * 𝔼[A]` for the specified
`gridNorm`: it has no dense combinatorial-rectangle structure detectable by
`k × l` grids. For a Boolean matrix `B` the notion is the instance
`A := fun x y => if B x y then 1 else 0`, with `𝔼[A]` the density `δ`. The
mathematical domain is nonempty finite index types with `k, l ≥ 1`.

## Sources

- Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451; A. Abboud, N. Fischer, Z. Kelley, S. Lovett and R. Meka, "New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095.
