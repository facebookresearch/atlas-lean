# Whitening matrix of Algorithm 3

`IsWhitening M₂ W`: `W = E diag((√dᵢ)⁻¹)` for a
matrix `E` with `Eᵀ E = 1` and a vector `d` with `M₂ = E diag(d) Eᵀ`; the entry `(√dᵢ)⁻¹` is
`0` when `dᵢ ≤ 0`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, Algorithm 3, line 3.
