# The mass of a regularized solution tends to its initial mass

Let `Ω ⊆ ℝⁿ` be a bounded
smooth domain with defining function `ρ` (`IsSmoothBoundedDomain`), and let `m`, `p`, `v` be a
classical solution of the regularized problem with parameters `P`, diffusivity `D`, exponent `θ`,
regularization `ε` and initial data `m₀`, `p₀`, `v₀` (`IsClassicalSolutionReg`). Then
`∫_Ω m(·, t) → ∫_Ω m₀` as `t → 0⁺`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3: the regularized solutions of Lemma 3.3, which are continuous on `Ω̄ × [0, T_ε)`, and their masses in (3.15).
