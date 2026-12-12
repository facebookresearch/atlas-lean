# Disease-free state when only the least-immune stage is boosted

If `δ ≥ 0`, `μ > 0`,
`n ≥ 1`, `w ≥ 0` and `k ≤ n`, write `σ = δ / (δ + μ)` and `ν = 1 - σ^n * (w / (w + μ))`. Then
`dfeStage n (schemeB n P w) k` is `ν⁻¹ * (μ / (δ + μ)) * (w / (w + μ)) * σ^k` for `k < n`, and
`ν⁻¹ * (μ / (w + μ))` for `k = n`.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Section 3.2, Eq. (3.10).
