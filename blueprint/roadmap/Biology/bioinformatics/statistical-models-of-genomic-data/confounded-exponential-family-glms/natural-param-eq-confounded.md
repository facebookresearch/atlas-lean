# Confounded decomposition of the natural parameters

For every `D ∈ ℝ^(r×d)`,
`θ = B x + Γ z = (B + Γ D) x + Γ w` with `w = z - D x`. With `D` the projection coefficient,
regressing `θ` on `x` alone therefore gives the confounded coefficient `B + Γ D`, not the direct
effect `B` (`regressionCoef_naturalParam`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, equation (2.1).
