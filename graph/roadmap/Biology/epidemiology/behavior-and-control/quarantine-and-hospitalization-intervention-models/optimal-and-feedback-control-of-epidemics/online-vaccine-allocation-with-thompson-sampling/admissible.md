# Admissible

Admissible parameters, with population `P_i`, cost `C_i`, flows `f_ij`, neighbours `N_i`, rates
`β_i`, `γ_i` and mortality `λ_i`: `0 < n`; for every region `i`, `0 < P_i`, `0 < C_i`, positive
outflow `0 < ∑_j f_ij` and inflow `0 < ∑_j f_ji` (the inflow makes the turnover time finite),
`0 ≤ β_i`, `0 ≤ γ_i` and `λ_i ∈ [0, 1]`; every flow `f_ij ≥ 0`, with `f_ij = 0` for `j ∉ N_i`;
balanced flows `p_ij P_i = p_ji P_j`, where `p` is `flowRate`; and proportional outflow
`∑_j f_ij = ρ P_i`, where `ρ` is `mobilityRatio`.
