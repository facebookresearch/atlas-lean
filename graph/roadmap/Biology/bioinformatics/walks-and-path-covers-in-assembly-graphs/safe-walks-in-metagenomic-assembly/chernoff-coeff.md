# Chernoff coefficient

For `P Q : S → ℝ` on a finite type and `τ : ℝ`,
`chernoffCoeff P Q τ = ∑ y, P y ^ τ * Q y ^ (1 - τ)`, with real powers (`Real.rpow`, so
`0 ^ 0 = 1` and `0 ^ τ = 0` for `τ ≠ 0`).

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.4, equation (3).
