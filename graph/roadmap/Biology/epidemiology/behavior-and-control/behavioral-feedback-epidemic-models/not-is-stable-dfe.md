# Instability of the disease-free equilibrium of the multigroup adaptive NIMFA model when `R₀ > 1` and solutions exist

**Instability of the disease-free equilibrium of the multigroup adaptive NIMFA model when
`R₀ > 1` and solutions exist.** Let `p` be parameters of the model (`Params`) with at least one
community, with `R₀ = ρ(M V⁻¹)` (`Params.R0`) exceeding `1`, and suppose that every feasible state
`(y₀, z₀)` (`IsFeasible`) is the initial state of some solution (`Params.IsSolution`). Then the
disease-free equilibrium is not Lyapunov stable (`Params.IsStableDFE`). No regularity of the
awareness functions is assumed; the proof uses the uniform escape of `Params.exists_escape`.

Derived here, not stated in the source: Corollary 4 of M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states that "the DFE is
locally (hence, globally) unstable when `R₀ > 1`", for the source's model; this form, with the
existence of solutions as a hypothesis in place of twice continuously differentiable awareness
functions (item 6 of `reproductionNumber_and_equilibria`), is ours.
