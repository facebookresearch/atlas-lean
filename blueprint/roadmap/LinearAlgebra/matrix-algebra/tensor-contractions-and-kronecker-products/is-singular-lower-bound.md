# Lower bound on a singular value

`IsSingularLowerBound A k s`: there is a matrix `E`
with `k` orthonormal columns (`Eᵀ E = 1`) such that
`s * √(x ⬝ᵥ x) ≤ √((A *ᵥ (E *ᵥ x)) ⬝ᵥ (A *ᵥ (E *ᵥ x)))` for every `x : Fin k → ℝ`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2 (the quantities `σ₁`, `σ₂`, `σ₃`).
