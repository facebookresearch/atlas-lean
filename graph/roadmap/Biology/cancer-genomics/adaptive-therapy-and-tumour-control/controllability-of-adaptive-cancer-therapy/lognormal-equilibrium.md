# Lognormal equilibrium of Gompertz growth

With `γ = σ² / μ` and `k = log x_L - γ`,
`f^∞(x) = exp(-(log x - k)² / (2 γ)) / (√(2 π γ) x)` for `x > 0`, and `0` for `x ≤ 0`. The
formula is meant for `μ > 0`, `σ ≠ 0` and `x_L > 0`. If `γ ≤ 0`, then `√(2 π γ) = 0` and
Lean's convention `1 / 0 = 0` make the value `0`; `log` is `Real.log`, with `log 0 = 0` and
`log x_L = log |x_L|`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.2, the lognormal density after equation (13).
