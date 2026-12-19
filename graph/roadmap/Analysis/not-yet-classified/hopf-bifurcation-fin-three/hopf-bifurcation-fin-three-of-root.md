# Hopf bifurcation on `ℝ³`, for a curve of eigenvalues

Let `F : ℝ × ℝ³ → ℝ³` be `C^∞`
on an open set `U` containing `(μ₀, x_e(μ₀))`, let `x_e` be continuous at `μ₀` with
`F(μ, x_e(μ)) = 0` for all `μ` near `μ₀`, and let `ω₀ > 0`. Suppose that every root with zero
real part of the characteristic polynomial (over `ℂ`) of the derivative of `F(μ₀, ·)` at
`x_e(μ₀)` is `iω₀` or `-iω₀`, and that `λ : ℝ → ℂ` is a curve such that `λ(μ)` is a root of the
characteristic polynomial of the derivative of `F(μ, ·)` at `x_e(μ)` for all `μ` near `μ₀`,
`λ(μ₀) = iω₀`, and `λ` has derivative `λ'` at `μ₀` with `Re λ' ≠ 0`. Then for every `ε > 0`
there are a parameter `μ` with `|μ - μ₀| < ε`, a period `T > 0` with `|T - 2π / ω₀| < ε` and a
solution `γ` of `γ' = F(μ, γ)` on all of `ℝ` that is `T`-periodic, not constant, and stays within
`ε` of `x_e(μ₀)` in the maximum distance.

The root `iω₀` is not assumed simple: for a real `3 × 3` matrix this follows from the other
hypotheses.

Proof: `hopf_bifurcation_fin_three`. Writing the characteristic polynomial at `x_e(μ)` as
`λ³ + Ψ₁(μ) λ² + Ψ₂(μ) λ + Ψ₃(μ)`, the root `iω₀` gives `Ψ₂(μ₀) = ω₀²` and
`Ψ₃(μ₀) = Ψ₁(μ₀) ω₀²`, and the hypothesis on the imaginary axis excludes the root `0`, so
`Ψ₁(μ₀) ≠ 0`. Near `μ₀` the curve `λ` is the root of the characteristic polynomial near `iω₀`,
whose real part has derivative `-(Ψ₁ Ψ₂ - Ψ₃)'(μ₀) / (2 (Ψ₁(μ₀)² + Ψ₂(μ₀)))` at `μ₀`; so
`Re λ' ≠ 0` gives `(Ψ₁ Ψ₂ - Ψ₃)'(μ₀) ≠ 0`.

## Sources

- derived here.
