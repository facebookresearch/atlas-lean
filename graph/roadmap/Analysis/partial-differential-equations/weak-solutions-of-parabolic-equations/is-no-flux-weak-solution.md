# Weak solution of a no-flux Fokker–Planck problem

For `Ω ⊆ ℝⁿ`, a final time `T_f`,
dispersions `σ = (σ₁, …, σₙ)`, a drift field `V : ℝ → ℝⁿ → ℝⁿ` and an initial density `f₀`, a
map `f : ℝ → ℝⁿ → ℝ` is a weak solution of `∂ₜf + ∇ · (V f) = ½ ∑ⱼ σⱼ² ∂ⱼ²f` in
`Q = (0, T_f) × Ω` with `(σⱼ² ∂ⱼf / 2 - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and `f(0) = f₀` if

* `f₀ ∈ L²(Ω)`, `f ∈ C([0, T_f]; L²(Ω))` (`MemCSobolev 0`) and `f ∈ L²(Q)`;
* there are `Dⱼf ∈ L²(Q)` such that, for almost every `t ∈ (0, T_f)` and every `j`, `Dⱼf t` is
  the weak partial derivative `∂ⱼ(f t)` on `Ω` (`IsWeakDerivOn Ω (Pi.single j 1)`);
* for every test function `ψ` on `ℝⁿ` (`IsTestFunctionOn univ`) and every `t ∈ [0, T_f]`,
  `∫_Ω f(t) ψ = ∫_Ω f₀ ψ - ∫₀ᵗ ∫_Ω ∑ⱼ (σⱼ² Dⱼf(τ) / 2 - Vⱼ(τ) f(τ)) ∂ⱼψ dx dτ`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

## Sources

- S. Roy and S. Pal, "Optimal personalized therapies in colon-cancer induced immune response using a Fokker-Planck framework", arXiv:2209.03812, Section 3.2, (3.7)–(3.10), and Section 3.3, Proposition 3.1 (the class `L²(0, T_f; H¹(Ω)) ∩ C([0, T_f]; L²(Ω))`).
