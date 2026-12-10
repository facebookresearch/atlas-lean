# Reproduction number when only the least-immune stage is boosted

If `δ ≥ 0`, `μ > 0`,
`n ≥ 1` and `w ≥ 0`, write `σ = δ / (δ + μ)` and `A = (μ / (δ + μ)) * ∑_{k < n} β k * σ^k`. Then
`R0 n (schemeB n P w) = (μ * β n + A * w) / ((μ + (1 - σ^n) * w) * (r + μ))`.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), proof of Theorem 3.2 (c) (the threshold `T` as a function of `ξ = ω_n / (ω_n + μ)`, before Eq. (3.15)).
