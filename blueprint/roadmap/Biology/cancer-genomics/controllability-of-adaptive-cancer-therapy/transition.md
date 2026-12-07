# Transition function of the kinetic tumour growth model

For a relative tumour volume
`y = x / x_L`, a growth rate `μ` and a growth exponent `δ`, `Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)`
for `δ ≠ 0` (with `Real.rpow`) and `Φ_0(y) = -(μ / 2) log y` for `δ = 0`. The source's
deterministic growth law is `dx/dt = Φ_δ(x / x_L) x`, von Bertalanffy growth for
`-1 ≤ δ < 0` and Gompertz growth for `δ = 0`. The function is meant for `y > 0`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.1, equations (3), (4) and (5), and Section 2.2, equation (10).
