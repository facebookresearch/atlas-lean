# First symmetrization matrix of Algorithm 1

For a node projection `U`, a path
projection `UH`, the co-occurrence matrix `P₂₃` of the node at time `2` with the path at time
`3`, and the co-occurrence matrix `P₁₃` of the path at times `1` and `3`, this is
`(Uᵀ P₂₃ UH) (UHᵀ P₁₃ UH)⁻¹`; Mathlib's inverse of a singular matrix is `0`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1, Algorithm 1, line 7.
