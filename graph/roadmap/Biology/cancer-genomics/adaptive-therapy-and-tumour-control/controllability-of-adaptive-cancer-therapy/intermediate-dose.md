# Intermediate dose of the hypofractionated schedule

`d* = φ₀⁻¹(γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max)`, with `K = minDoseCount N`,
`φ₀ r = α₀ δ r + β₀ δ² r²` and `φ₀⁻¹ = phi0Inv`. It equals `d_max` when the quotient defining `K` is
a natural number (zero included), see `intermediateDose_eq_dmax`.

## Sources

- Fernández and Fernández, arXiv:2102.08237, (24).
