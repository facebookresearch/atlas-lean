# The mass bound `B` from the switching balance

Let `P` be parameters, `Ω ⊆ ℝⁿ`, and
`m₀ε`, `p₀ε` approximating families such that the masses `∫_Ω m₀ε ε`, `ε ∈ (0, 1)`, form a set
bounded above. Fix `ε ∈ (0, 1)` and a function `M` with `M 0 = ∫_Ω m₀ε ε`, continuous on
`[0, ∞)`, with derivative `M' t` at every `t > 0` satisfying
`M' t ≤ λ A |Ω| - γ M t` (`A = pBound P Ω p₀ε`, `|Ω| = (volume Ω).toReal`). Then
`M t ≤ massBound P Ω p₀ε m₀ε` for every `t ≥ 0`.

## Sources

- N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies repellence", arXiv:2005.01444 (2020), Section 3, proof of Lemma 3.4 (the differential inequality for `∫_Ω m_ε` and the deduction of (3.15)).
