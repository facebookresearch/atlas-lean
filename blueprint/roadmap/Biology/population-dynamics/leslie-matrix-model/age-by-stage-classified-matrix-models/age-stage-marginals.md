# Age and stage marginals of the population vector

For every `s × ω` population matrix
`N`, `(I_ω ⊗ 1_sᵀ) vec N` is the marginal age distribution `j ↦ ∑_i N_ij`, and
`(1_ωᵀ ⊗ I_s) vec N` is the marginal stage distribution `i ↦ ∑_j N_ij`. Both are instances of
Roth's identity `vec (R N C) = (Cᵀ ⊗ R) vec N` (Mathlib's `Matrix.kronecker_mulVec_vec`).

## Sources

- H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen, "Age × stage-classified demographic analysis: a comprehensive approach", Ecological Monographs 88(4) (2018), 560–584, Box 1, Eqs. (26)–(27), https://doi.org/10.1002/ecm.1306.
