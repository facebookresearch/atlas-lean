# Hopf bifurcation on `ℝ³`

Let `F : ℝ × ℝ³ → ℝ³` be `C¹` on an open set `U`, let the
matrix `J(μ, x)` be the derivative of `F(μ, ·)` at `x` for `(μ, x) ∈ U`, with entries `C¹` on `U`,
and let `e : ℝ → ℝ³` be continuous at `μ₀`, with `(μ₀, e(μ₀)) ∈ U` and `F(μ, e(μ)) = 0` for all
`μ` near `μ₀`. Write the characteristic polynomial of `J(μ, e(μ))` as
`λ³ + Ψ₁(μ) λ² + Ψ₂(μ) λ + Ψ₃(μ)`. If `Ψ₁(μ₀) ≠ 0`, `Ψ₂(μ₀) > 0`, `Ψ₁(μ₀) Ψ₂(μ₀) = Ψ₃(μ₀)`
and `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative `c` at `μ₀`, then for every `ε > 0` there are a
parameter `μ` with `|μ - μ₀| < ε`, a period `T > 0` with `|T - 2π / √Ψ₂(μ₀)| < ε` and a solution
`γ` of `γ' = F(μ, γ)` on all of `ℝ` that is `T`-periodic, not constant, and stays within `ε` of
`e(μ₀)` in the maximum distance.

At `μ₀` the eigenvalues of `J(μ₀, e(μ₀))` are `-Ψ₁(μ₀)` and `±i √Ψ₂(μ₀)`, and `c ≠ 0` says that
the real part of the eigenvalue curve through `i √Ψ₂(μ₀)` has a nonzero derivative at `μ₀`.

Proof: in the coordinates `x = e(μ) + r y`, the return map `y(0) ↦ y(T) - y(0)`, as a function
of `μ`, of `T` and of one coordinate of `y(0)`, has at `r = 0` a zero at `(μ₀, 2π / √Ψ₂(μ₀))`
with invertible derivative, because `c ≠ 0`. Brouwer's fixed-point theorem gives it a zero for
every small `r > 0`, and the solution through that zero is periodic.

## Sources

- derived here.
