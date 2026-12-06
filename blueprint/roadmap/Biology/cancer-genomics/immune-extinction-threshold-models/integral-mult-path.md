# Mean of the explicit multiplicative-noise path

Let `W` be a pre-Brownian motion under
`P` (`IsPreBrownianReal`) with measurable coordinates and continuous paths, let `f` be continuous
with `f u ≥ 0` for `u ≥ 0`, and let `c₀ ≥ 0`. Then for every time `t`,
`E [multPath σ η c₀ f W t] = meanCurve η c₀ f t = c₀ e^{-η t} + ∫_0^t f(s) e^{-η (t - s)} ds`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (6), for the solution (5) of Theorem 3.
