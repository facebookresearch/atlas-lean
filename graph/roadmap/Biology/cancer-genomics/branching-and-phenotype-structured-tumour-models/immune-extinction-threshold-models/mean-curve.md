# Biomarker mean curve

For a clearance rate `η`, an initial level `c₀` and a shedding rate
`f`, `meanCurve η c₀ f t = c₀ e^{-η t} + ∫_0^t f(s) e^{-η (t - s)} ds`; for `t < 0` the integral
is the oriented interval integral.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (6).
