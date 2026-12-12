# Explicit solution of the generalized-growth model

For `r > 0`, `0 ≤ p ≤ 1`
and `C₀ > 0`, a positive cumulative-case curve satisfying `C' = r * C ^ p` and
`C(0) = C₀` on nonnegative time is `C₀ * exp (r * t)` when `p = 1`, and
`(C₀ ^ (1 - p) + (1 - p) * r * t) ^ (1 / (1 - p))` when `p < 1`.
At `p = 0`, incidence is the constant `r` and cumulative cases are `C₀ + r * t`.
For `0 < p < 1`, the ratios of cumulative cases to `t ^ (1 / (1 - p))` and
incidence to `t ^ (p / (1 - p))` tend respectively to
`((1 - p) * r) ^ (1 / (1 - p))` and `r * ((1 - p) * r) ^ (p / (1 - p))`.
Derivatives are taken on `[0, ∞)`, one-sided at `0`, and the incidence is that derivative.

Viboud, Simonsen and Chowell (2016, Sec. 2.2) give the solution
`C(t) = (r * t / m + C₀ ^ (1 / m)) ^ m`, a polynomial of degree `m`, for `p = 1 - 1 / m`
with `m` a positive integer; the closed form for real `p` and the limits follow by
separating variables.

## Sources

- G. Chowell, "Fitting dynamic models to epidemic outbreaks with quantified uncertainty: A primer for parameter uncertainty, identifiability, and forecasts", Infectious Disease Modelling 2(3) (2017), 379–398, §2.1.1, Eq. (1), <https://doi.org/10.1016/j.idm.2017.08.001>; C. Viboud, L. Simonsen and G. Chowell, "A generalized-growth model to characterize the early ascending phase of infectious disease outbreaks", Epidemics 15 (2016), 27–37, Sec. 2.2.
