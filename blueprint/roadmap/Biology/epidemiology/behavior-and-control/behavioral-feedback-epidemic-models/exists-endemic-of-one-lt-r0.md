# Endemic equilibrium of the multigroup adaptive NIMFA model when `R₀ > 1`, for continuous awareness and positive link creation

**Endemic equilibrium of the multigroup adaptive NIMFA model when `R₀ > 1`, for continuous
awareness and positive link creation.** Let `p` be parameters of the model (`Params`) with at
least one community. If every `f^br_ij` and every `f^cr_ij` is continuous on `[0, 1]³`, every
`f^cr_ij` is positive on `[0, 1]³`, and `R₀ = ρ(M V⁻¹)` (`Params.R0`) exceeds `1`, then there is
an equilibrium `(y, z)` (`Params.IsEquilibrium`) with every prevalence `y_i > 0`.

This is our derivation, not a statement of the source. M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), state as their Conjecture 6
that the model admits an equilibrium with every prevalence positive whenever `R₀ > 1`; this
theorem proves it under continuity and positive link creation. As stated, the conjecture fails:
the parameters `paramsC` of the test file meet the source's standing assumptions (nonnegative
rates and awareness functions, an irreducible infection matrix, non-decreasing `f^br_ij` and
non-increasing `f^cr_ij`, here also continuous) and have `R₀ > 1`, but no equilibrium with every
prevalence positive.
