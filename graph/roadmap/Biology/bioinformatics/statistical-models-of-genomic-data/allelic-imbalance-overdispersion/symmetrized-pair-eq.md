# Symmetrized second moment of three-view moments

For matrices `A`, `C` (rows indexed
like `UH`), `O₂` (rows indexed like `U`) and weights `π`, put `P₂₃ = O₂ diag(π) Cᵀ`,
`P₁₃ = A Cᵀ` and `P₁₂ = A O₂ᵀ`. If `UHᵀ A` and `UHᵀ C` are invertible, the symmetrized second
moment built from them is `Θ diag(π) Θᵀ` with `Θ = Uᵀ O₂`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, Lemma 8.
