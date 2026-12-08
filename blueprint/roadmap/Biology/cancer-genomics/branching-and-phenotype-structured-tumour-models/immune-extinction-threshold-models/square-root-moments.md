# Mean and variance of the square-root-noise biomarker SDE

Let `W` be a Brownian motion
under the probability measure `P` (`IsBrownianReal`), adapted to the filtration `F`, with every
increment `W t - W s`, `s ≤ t`, independent of `F s`. Let `f` be continuous with `f t ≥ 0` for
`t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real. If `C` solves
`dC = (f(t) - η C) dt + σ √C dW`, `C 0 = c₀` (`IsSolutionFrom` with `g y = σ √y`, started at
time `0`), then at every time `t` the level `C t` is square integrable, its mean is
`meanCurve η c₀ f t` and its variance is `sqrtVariance σ η c₀ f t`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Theorem 5, Eq. (8), and Appendix B.1.5, Eq. (B30).
