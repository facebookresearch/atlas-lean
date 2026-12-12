# Solutions of the multigroup adaptive NIMFA model escape the disease-free equilibrium when `R₀ > 1`

**Solutions of the multigroup adaptive NIMFA model escape the disease-free equilibrium when
`R₀ > 1`.** Let `p` be parameters of the model (`Params`) with at least one community, and let
`R₀ = ρ(M V⁻¹)` with `M_ij = β_ij z^DFE_ij` and `V = diag(δ_i)` (`Params.R0`) exceed `1`. Then
there is `ε > 0` such that every solution `(y, z)` (`Params.IsSolution`) with `y_i(0) > 0` for
every community `i` has `‖y(t)‖ ≥ ε` or `‖z(t) - z^DFE‖ ≥ ε` (sup norms) at some time `t ≥ 0`.
No regularity of the awareness functions is assumed.

Derived here, not stated in the source: Corollary 4 of M. A. Achterberg, M. Sensi and S.
Sottile, Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), states that "the DFE is
locally (hence, globally) unstable when `R₀ > 1`"; it does not state this uniform escape.
