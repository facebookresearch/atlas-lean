# Biomarker variance curve under multiplicative noise

With `m = meanCurve η c₀ f`,
`multVariance σ η c₀ f t = c₀² e^{(σ² - 2η) t} + ∫_0^t 2 e^{(σ² - 2η)(t - s)} m(s) f(s) ds - m(t)²`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (7).
