# Is Heterogeneous Solution

`(Sd, I, R)` solves the heterogeneous SIR system with quadratic transmission
`β(a) = β₀ + β₁ a²`, removal rate `γ`, population size `N`, linear background drift
`μ_b(t, a) = -μ₀(t) a` and trait-independent diffusion `σ² / 2 = D(t)`: the density equation
`∂_t S = -β(a) I S / N + μ₀ S + μ₀ a ∂_a S + D ∂_a² S` on `a > 0`, the infected equation
with `∫ β(a) S(t, a) da` over `a > 0`, `R' = γ I`, and the Neumann boundary condition
`∂_a S = 0` at `a = 0`, for all times `t ≥ 0`. The trait derivatives `∂_a` and `∂_a²` are
`deriv`, which is `0` at points where the profile `Sd t` is not differentiable, and the Neumann
condition reads the two-sided `deriv (Sd t) 0`, which depends on the values of `Sd t` for
`a < 0`; no differentiability is required.
