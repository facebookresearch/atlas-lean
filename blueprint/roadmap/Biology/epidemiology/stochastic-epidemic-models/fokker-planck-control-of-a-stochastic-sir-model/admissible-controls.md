# Admissible controls

For a final time `T`, bounds `ub` and a variation bound `M`, the set
`U_ad` of controls `U : ℝ → Fin 3 → ℝ` with `U t ∈ controlBox ub` for every `t ∈ [0, T]` and whose
components `t ↦ U t i` have total variation (`eVariationOn`) at most `M` on `[0, T]`; values at
times outside `[0, T]` are unconstrained.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, the rectangle `R_U` and the admissible set (10) with the total variation (11).
