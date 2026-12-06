# Variance of the explicit multiplicative-noise path

Let `W` be a pre-Brownian motion under
`P` (`IsPreBrownianReal`) with measurable coordinates and continuous paths, let `f` be continuous
with `f u ≥ 0` for `u ≥ 0`, and let `c₀ ≥ 0`. Then for every time `t`, `multPath σ η c₀ f W t` is
square integrable and its variance is `multVariance σ η c₀ f t`, that is
`c₀² e^{(σ² - 2η) t} + ∫_0^t 2 e^{(σ² - 2η)(t - s)} m(s) f(s) ds - m(t)²` with
`m = meanCurve η c₀ f`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 4, Eq. (7), for the solution (5) of Theorem 3.
