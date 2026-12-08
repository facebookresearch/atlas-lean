# Biomarker variance curve under square-root noise

With `m = meanCurve η c₀ f`,
`sqrtVariance σ η c₀ f t = c₀² e^{-2η t} + ∫_0^t (2 f(s) + σ²) e^{-2η (t - s)} m(s) ds - m(t)²`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), with the shift `ξ` and the scaling `1 / √c*` of the noise absorbed into `f` and `σ`.
