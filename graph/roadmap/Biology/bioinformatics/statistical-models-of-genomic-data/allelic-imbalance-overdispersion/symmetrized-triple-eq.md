# Symmetrized third moment of three-view moments

For matrices `A`, `C` (rows indexed
like `UH`), `O₂` (rows indexed like `U`) and weights `π`, put `P₂₃ = O₂ diag(π) Cᵀ`,
`P₁₃ = A Cᵀ`, `P₂₁ = O₂ Aᵀ`, `P₃₁ = C Aᵀ` and `P₁₂₃ = ∑ₕ Aₕ ⊗ (O₂)ₕ ⊗ Cₕ`. If `UHᵀ A` and
`UHᵀ C` are invertible, the symmetrized third moment built from them is
`∑ₕ πₕ Θₕ ⊗ Θₕ ⊗ Θₕ` with `Θ = Uᵀ O₂`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, Lemma 8.
