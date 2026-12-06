# Reproduction matrix of the two-group SIR model

For transmission rates `β = (β_ij)` and
initial susceptible numbers `S₀ = (S_1(0), S_2(0))`, the matrix `A` with entries
`a_ij = β_ij S_i(0)`, that is `A = !![β₁₁ S_1(0), β₁₂ S_1(0); β₂₁ S_2(0), β₂₂ S_2(0)]`
(indices `0, 1` in Lean for the groups `1, 2`).

## Sources

- A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, arXiv:2104.04136v2 (2021), Methods, Eq. (12); Sci. Rep. 12 (2022) 3012, Eq. (12).
