# DSA

The dynamical survival analysis (DSA) system written with densities per vertex of the graph,
under independent susceptible seeding with probability `s₀` (`ψ` the degree generating function,
right derivatives at `t = 0`): `x_θ' = −β x_SI / (s₀ ψ'(x_θ))`,
`x_SS' = −2β x_SS x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²)`,
`x_SI' = β (x_SS − x_SI) x_SI ψ''(x_θ) / (s₀ ψ'(x_θ)²) − (β + γ) x_SI`, `x_S' = −β x_SI`,
`x_I' = β x_SI − γ x_I`, with `x_θ(0) = 1`, `x_SS(0) = s₀² ψ'(1)`, `x_SI(0) = s₀ (1 − s₀) ψ'(1)`,
`x_S(0) = s₀`, `x_I(0) = 1 − s₀`, and `0 < x_θ ≤ 1`, `x_S > 0`, `x_SS, x_SI, x_I ≥ 0` for `t ≥ 0`.
Kiss, Kenah and Rempała (2023), Eqs. (8)–(9), state the system per initially susceptible vertex,
with coefficients `ψ''(x_θ)/ψ'(x_θ)²` and `1/ψ'(x_θ)` and initial values `x_S(0) = 1`, `x_I(0) = ρ`,
`x_SS(0) = μ`, `x_SI(0) = μρ`.
