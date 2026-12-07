# Explicit multiplicative-noise biomarker path

`multPath σ η c₀ f W t ω = c₀ Φ(0, t) + ∫_0^t Φ(u, t) f(u) du`, with
`Φ = propagator σ η W` evaluated at `ω`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5).
