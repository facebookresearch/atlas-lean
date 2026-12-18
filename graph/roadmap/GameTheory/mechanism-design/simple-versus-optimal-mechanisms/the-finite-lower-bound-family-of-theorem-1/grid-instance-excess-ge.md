# The excess of the grid instance

If `GridConstants a b δ` (`1 < a ≤ b`, `0 < δ ≤ a - 1`)
and `b - n δ = a`, then `gridTheta a b δ * (Φ(a) - Φ(b)) ≤ excess (gridInstance b δ n)`, where
`excess` is the excess formula `∑ (vᵢ - 1) qᵢ ∏_{j<i} (1 - qⱼ)`, the objective of Program (P3)
minus `2`; it is a formula, not the revenue of a mechanism.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Lemma 6 (Section 3.3), for one finite grid and with explicit errors; no limit is taken.
