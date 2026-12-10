# Weak solution of a no-flux Fokker–Planck problem with diagonal diffusion

For
`Ω ⊆ ℝⁿ`, a final time `T_f`, diffusion coefficients `a t x j = aⱼ(t, x)`, a drift field
`V : ℝ → ℝⁿ → ℝⁿ` and an initial density `f₀`, a map `f : ℝ → ℝⁿ → ℝ` is a weak solution of
`∂ₜf + ∇ · (V f) = ½ ∑ⱼ ∂ⱼ²(aⱼ f)` in `Q = (0, T_f) × Ω` with
`(½ ∂ⱼ(aⱼ f) - Vⱼ f)ⱼ · n̂ = 0` on `∂Ω` and `f(0) = f₀` if

* `f₀ ∈ L²(Ω)`, `f ∈ C([0, T_f]; L²(Ω))` (`MemCSobolev 0`) and `f ∈ L²(Q)`;
* there are `Dⱼf ∈ L²(Q)` such that, for almost every `t ∈ (0, T_f)` and every `j`, `Dⱼf t` is
  the weak partial derivative `∂ⱼ(f t)` on `Ω` (`IsWeakDerivOn Ω (Pi.single j 1)`);
* for every test function `ψ` on `ℝⁿ` (`IsTestFunctionOn univ`) and every `t ∈ [0, T_f]`,
  `∫_Ω f(t) ψ = ∫_Ω f₀ ψ - ∫₀ᵗ ∫_Ω ∑ⱼ (½ (aⱼ Dⱼf + (∂ⱼaⱼ) f) - Vⱼ f)(τ) ∂ⱼψ dx dτ`, where
  `∂ⱼaⱼ` is the classical partial derivative `partialDeriv j` of `x ↦ aⱼ(τ, x)`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, the Fokker–Planck equation (6) with the flux (7), the zero-flux boundary condition and Proposition 2.1 (the solution class).
