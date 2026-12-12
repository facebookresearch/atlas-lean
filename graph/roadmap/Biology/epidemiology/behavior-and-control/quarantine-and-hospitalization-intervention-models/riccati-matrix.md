# Riccati Matrix

The left side `Mᵀ P + P M + P N G V⁻¹ Gᵀ Nᵀ P + (H - K C)ᵀ W (H - K C)` of the algebraic
Riccati inequality of the observer with gains `J`, `L`, `K`, Lyapunov matrix `P` and weights `V`
and `W`, where `M = A - L C A - J C`, `N = 1 - L C` and `V⁻¹` is the inverse of `V`, taken to be
`0` when `V` is singular. For `V = 1` and `W = ℓ² 1` it is
`Mᵀ P + P M + P N G Gᵀ Nᵀ P + ℓ² (H - K C)ᵀ (H - K C)` (`riccatiMatrix_one_smul_one`).
