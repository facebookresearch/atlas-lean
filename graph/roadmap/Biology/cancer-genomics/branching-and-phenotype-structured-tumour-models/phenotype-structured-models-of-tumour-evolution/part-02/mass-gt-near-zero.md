# A larger initial mass breaks the bound with `∫ m₀` for small times

Let `Ω ⊆ ℝⁿ` be a
bounded smooth domain with defining function `ρ`, `P` parameters, `m₀` a function, `m₀ε`,
`p₀ε`, `v₀ε` approximating families, and fix `ε`. Let `m`, `p`, `v` be a classical solution of
the regularized problem with diffusivity `D`, exponent `θ`, regularization `ε` and initial data
`m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`). If
`∫_Ω m₀ε ε > max {∫_Ω m₀, λA|Ω|/γ}` (`A = pBound P Ω p₀ε`, `|Ω| = (volume Ω).toReal`), then
`∫_Ω m(·, t) > max {∫_Ω m₀, λA|Ω|/γ}` for all sufficiently small `t > 0`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3: the regularized solutions of Lemma 3.3 and the level in the bound (3.15).
