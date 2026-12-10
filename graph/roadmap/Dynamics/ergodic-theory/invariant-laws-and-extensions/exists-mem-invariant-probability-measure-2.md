# Invariant measures on the `ω`-limit set of a trajectory

Let `Φ` be a continuous semiflow
on a metric space `X` with its Borel σ-algebra, and `γ : ℝ → X` a complete trajectory of `Φ`
(`γ (s + t) = Φ t (γ s)` for all real `s` and `t ≥ 0`) whose future `γ (s)`, `s ≥ 0`, lies in a
compact set `C`. Then there is an invariant Borel probability measure `μ` of `Φ` carried by the
`ω`-limit set `{p | MapClusterPt p atTop γ}` of `γ` such that, for every bounded continuous
`g : X → ℝ` and real `c`, if `c ≤ T⁻¹ ∫_0^T g (γ s) ds` for all large `T` then `c ≤ ∫ g dμ`, and
if `T⁻¹ ∫_0^T g (γ s) ds ≤ c` for all large `T` then `∫ g dμ ≤ c`.

## Sources

- J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85 (2022) 54, Appendix A, proof of Lemma 2 (the forward empirical measures `η_t^+`); N. Kryloff and N. Bogoliouboff, Ann. of Math. 38 (1937), 65–113.
