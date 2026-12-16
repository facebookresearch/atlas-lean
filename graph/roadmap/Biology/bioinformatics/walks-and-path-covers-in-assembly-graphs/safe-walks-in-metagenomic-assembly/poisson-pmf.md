# Poisson law as a PMF

For a rate `λ ≥ 0`, `Measure.toPMF` of Mathlib's
`poissonMeasure λ`, the sum over `k` of `exp (-λ) λ ^ k / k!` times the Dirac mass at `k`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.1, `N_{i,j} ~ Poisson(λ)`.
