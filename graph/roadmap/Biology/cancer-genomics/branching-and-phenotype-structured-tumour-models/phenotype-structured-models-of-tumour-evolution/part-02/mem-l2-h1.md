# Membership in `L²((0, T); W^{1,2}(Ω))` with a given weak gradient

A function
`u : ℝⁿ → ℝ → ℝ` and a gradient `G : Fin n → ℝⁿ → ℝ → ℝ` satisfy this when `(x, t) ↦ u x t` and
every `(x, t) ↦ G i x t` lie in `L²(Ω × (0, T))`, and for almost every `t ∈ (0, T)` the slices
`u · t` and `G i · t` lie in `L²(Ω)` and `G i · t` is the weak partial derivative `∂ᵢ(u · t)` on
`Ω` (`IsWeakPartialDerivOn`).

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3, the spaces `L²((0,T); W^{1,2}(Ω))` in Definition 3.1.
