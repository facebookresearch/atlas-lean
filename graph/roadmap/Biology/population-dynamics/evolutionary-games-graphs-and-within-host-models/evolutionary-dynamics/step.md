# Map of the Darwinian population model

The update
`(x, θ) ↦ (x G(x, θ), θ + σ² ∂_θ ln G(x, θ))` of the density `x` and the mean trait `θ`, where
`G` is `fitness` and `∂_θ ln G(x, θ)` is the derivative at `θ` of `θ' ↦ ln G(x, θ')`, for
arbitrary real parameters: `ln y` is read as `ln |y|`, with `ln 0` read as `0`, and the
derivative is read as `0` where that function is not differentiable.

Kwessi's version, system (3.1): `x_{t+1} = x_t G(x_t, θ_t, u_t)`,
`θ_{t+1} = θ_t + σ² g(x_t, θ_t, u_t)`, with `G(x, θ, u) = b(θ) e^{-c_u(θ) x}` and the score
`g = ∂_θ ln G`, for a constant `u` and positive constants `σ, b₀, c₀, κ, w`.

## Sources

- E. Kwessi, "Information theory in a Darwinian evolution population dynamics model", arXiv:2403.05044 (2024), Section 3.1, system (3.1).
