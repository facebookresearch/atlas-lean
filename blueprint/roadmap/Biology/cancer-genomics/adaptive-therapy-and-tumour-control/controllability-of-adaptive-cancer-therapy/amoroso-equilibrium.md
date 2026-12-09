# Amoroso equilibrium of von Bertalanffy growth

With the shape `k` (`amorosoShape`) and
the scale `θ` (`amorosoScale`),
`f^∞(x) = (|δ| / Γ(k / |δ|)) θ ^ k / x ^ (k + 1) exp(-(θ / x) ^ |δ|)` for `x > 0`, and `0` for
`x ≤ 0`: the generalized inverse gamma (Amoroso) form, with `Real.rpow` powers and `Γ` the real
Gamma function. The formula is meant for `δ < 0`, `μ > 0`, `σ ≠ 0` and `x_L > 0`; it depends on
`δ` only through `|δ|`, and at `δ = 0` the factor `|δ|` makes the value `0`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.2, the Amoroso density after equation (13).
