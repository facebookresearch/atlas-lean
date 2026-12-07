# The $(k,\ell)$-grid norm

For `A : X → Y → NNReal` on finite types and
`k, l : ℕ`, `‖A‖_{U(k,l)}` is the `1/(k*l)` real power of the `(k,l)`-grid
average. On nonempty finite `X`, `Y` with `k, l ≥ 1` this is the grid norm
`(𝔼_{x_1,…,x_k} 𝔼_{y_1,…,y_l} ∏_{i,j} A(x_i,y_j))^{1/(kl)}`. Values on empty
types or zero parameters are junk.

Remark (not proved here): on nonempty finite `X`, `Y` with `k, l ≥ 1` the grid norm is at
least the mean `𝔼[A]`, with near-equality for random-like matrices.

## Sources

- Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451; A. Abboud, N. Fischer, Z. Kelley, S. Lovett and R. Meka, "New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095; Z. Kelley and R. Meka, "Strong Bounds for 3-Progressions", FOCS (2023), arXiv:2302.05537.
