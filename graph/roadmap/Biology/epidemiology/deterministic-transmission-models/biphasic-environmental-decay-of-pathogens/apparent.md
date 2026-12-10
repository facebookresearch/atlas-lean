# Two-compartment biphasic decay model: apparent parameters of an observation

For an
observation `Y` (`total`: the total population `E = E₁ + E₂`; `labile`: the labile population
`E₁`) and parameters `p`, the apparent parameters `(a, b, c, d, h)` with
`a = λ - tr M` and `b = -λ`, where `M` is the system matrix with rows `(-(θ₁ + δ₁), δ₂)` and
`(δ₁, -(θ₂ + δ₂))` and `λ = (tr M + √(tr M ^ 2 - 4 det M)) / 2` is its `leadingEigenvalue`, that
is, `a = (S + √D) / 2` and `b = (S - √D) / 2` with `S = θ₁ + θ₂ + δ₁ + δ₂` and
`D = (θ₁ + δ₁ - θ₂ - δ₂) ^ 2 + 4 δ₁ δ₂`; `c = (k - b) / (a - b)` and `h = (k' - b) / (a - b)`, where
`k = ρ θ₁ + (1 - ρ) θ₂` and `k' = η θ₁ + (1 - η) θ₂` for `E`, and `k = θ₁ + δ₁ + δ₂ (1 - 1 / ρ)`
and `k' = θ₁ + δ₁ + δ₂ (1 - 1 / η)` for `E₁`; and `d = ω` for `E`, `d = ρ ω` for `E₁`. Lean's
conventions apply: `x / 0 = 0`, and `√x = 0` for `x < 0`.

## Sources

- A. F. Brouwer et al., Environmental Science & Technology 51(4) (2017), 2186–2196, Eqs. (7)–(9); Eq. (9) writes `c` and `h` for `E₁` as `(δ₂ / ρ + θ₂ - a) / (b - a)` and `(δ₂ / η + θ₂ - a) / (b - a)`, the same numbers since `a + b = S`.
