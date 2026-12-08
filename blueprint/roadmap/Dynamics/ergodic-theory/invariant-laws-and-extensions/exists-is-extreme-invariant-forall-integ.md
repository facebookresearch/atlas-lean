# Extreme invariant maximizers

Let `X` be a Hausdorff space with `HasOuterApproxClosed`
(for example a metrizable space) and its Borel σ-algebra, let every `Φ t : X → X` be continuous,
let `A ⊆ X` be compact, and assume that some invariant probability measure `η` of `Φ` has
`η A = 1`. Then for every bounded continuous `h : X → ℝ` there is an extreme invariant measure `μ`
of `Φ` with `μ A = 1` and `∫ h dν ≤ ∫ h dμ` for every invariant probability measure `ν` of `Φ`
with `ν A = 1`.

## Sources

- derived here from the Bauer maximum principle (`exists_mem_extremePoints_forall_integral_le`); this replaces the ergodic decomposition in the proof of J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Appendix A, Lemma 2.
