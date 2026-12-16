# Deterministic volume approximations

**Deterministic volume approximations** `v_j(t)` (equation (6) of the source). `v_0(t) = N`
and `v_{j+1}(t) = ∫_0^t μ_{j+1} v_j(r) γ_d (α (t - r))^d dr` (interval integral), where `γ_d`
is the volume `EuclideanLaplacian.unitBallVolume d` of the open unit ball of `ℝᵈ`.

## Sources

- B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates", J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Section 2.3, equation (6).
