# Two-compartment biphasic decay model

`IsSolution p u E₁ E₂` says that the labile
population `E₁` and the resistant population `E₂` solve the model with parameters `p` and input
`u` on `t ≥ 0`: at every `t ≥ 0`,
`E₁' = -(θ₁ + δ₁) E₁ + δ₂ E₂ + η u` and `E₂' = δ₁ E₁ - (θ₂ + δ₂) E₂ + (1 - η) u`,
the derivatives taken within `t ≥ 0` (one-sided at `t = 0`), and `E₁(0) = ρ ω`,
`E₂(0) = (1 - ρ) ω`. The total population is `E₁ + E₂`.

## Sources

- A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196, Eq. (4) with its initial conditions; the derivatives within `t ≥ 0` are original to this formalization.
