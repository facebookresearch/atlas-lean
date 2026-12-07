# Top left singular vectors

`IsTopLeftSingular P U`: `Uᵀ U = 1`, the columns of `U`
are eigenvectors of `P Pᵀ` with eigenvalues `s` (`P Pᵀ U = U diag(s)`), and every `x` with
`Uᵀ x = 0` has `x ⬝ᵥ (P Pᵀ x) ≤ sᵢ (x ⬝ᵥ x)` for every `i`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1, Algorithm 1, line 3.
