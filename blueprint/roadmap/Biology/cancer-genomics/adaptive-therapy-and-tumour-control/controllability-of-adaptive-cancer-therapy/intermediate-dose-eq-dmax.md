# No intermediate dose when the count of minimal doses is exact

Let
`φ₀ r = α₀ δ r + β₀ δ² r²`. If the quotient `q = (N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)`
equals `K = minDoseCount N = ⌊q⌋`, that is, `q` is a natural number (zero included), then the
intermediate dose `d* = φ₀⁻¹(γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max)` equals `d_max`, so
`hypoSchedule N` has `K` doses `d_min` and `N - K` doses `d_max` (all `d_min` when `K ≥ N`).

## Sources

- Fernández and Fernández, arXiv:2102.08237, (22), (25) and Theorem 8 ii).
