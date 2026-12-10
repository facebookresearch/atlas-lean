# Conservation of mass

Let `Ω ⊆ ℝⁿ` be bounded and measurable, `T_f` a final time, `a`
diagonal diffusion coefficients, `V : ℝ → ℝⁿ → ℝⁿ` a drift field and `f₀` an initial density.
Every weak solution `f` of the no-flux Fokker–Planck problem
(`IsDiagonalNoFluxWeakSolution Ω T_f a V f₀ f`) satisfies `∫_Ω f(x, t) dx = ∫_Ω f₀(x) dx` for
every `t ∈ [0, T_f]`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, Proposition 2.1 (the unit mass of the density).
