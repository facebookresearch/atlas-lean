# Is Self Similar ODE

`(S, λ, I, R)` solves the self-similar ODE system with baseline transmission `β₀`,
heterogeneity coefficient `β₁`, removal rate `γ` and population size `N`, background drift
rate `μ₀` and diffusion coefficient `D`: `S' = -S I β̄ / N`,
`λ' = -I β₁ λ³ / N - μ₀ λ + D / λ`, `I' = S I β̄ / N - γ I`, `R' = γ I`, where
`β̄ = β₀ + β₁ λ²`, for all times `t ≥ 0` (derivatives in the sense of `HasDerivAt`).
