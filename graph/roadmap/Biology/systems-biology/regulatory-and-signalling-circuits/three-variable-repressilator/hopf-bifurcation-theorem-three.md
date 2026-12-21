# The local Hopf bifurcation theorem holds on `ℝ³`

`HopfBifurcationTheorem 3`: let
`F : ℝ × ℝ³ → ℝ³` be `C^∞` on an open set `U` containing `(μ₀, x_e(μ₀))`, let `x_e` be continuous
at `μ₀` with `F(μ, x_e(μ)) = 0` for `μ` near `μ₀`, and let `ω₀ > 0` be such that `iω₀` is a
simple root of the characteristic polynomial of the linearization of `F(μ₀, ·)` at `x_e(μ₀)`,
every root of that polynomial with zero real part is `±iω₀`, and a curve `λ` of roots for the
linearizations at `x_e(μ)` passes through `iω₀` at `μ₀` with derivative `λ'`, `Re λ' ≠ 0`. Then
for every `ε > 0` there are `μ` with `|μ - μ₀| < ε` and a nonconstant `T`-periodic solution of
`γ' = F(μ, γ)` on all of `ℝ` with `|T - 2π/ω₀| < ε` that stays within `ε` of `x_e(μ₀)`.

The simplicity of `iω₀` is not used: for a real `3 × 3` matrix it follows from the other
hypotheses.

Proof: `MathlibExt.Analysis.ODE.HopfBifurcationFinThree.hopf_bifurcation_fin_three_of_root`.

## Sources

- derived here.
