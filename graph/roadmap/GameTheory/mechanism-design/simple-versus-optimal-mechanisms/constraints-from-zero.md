# Constraint (C3.2) from the anonymous constraint

Let `L` be a `Valid` list in
nonincreasing order of value (`L.Pairwise GeFst`; the source's values decrease strictly) whose
buyers have `v > 1` and `0 < q < 1`. If `1 - x⁻² ≤ triProd L x` for every `x > 1`, then
`ConstraintsFrom 0 L`. The hypothesis follows when `L` together with the limiting triangular law
`TRI(∞)` has anonymous revenue formula at most `1` at every `x > 1`
(`one_sub_inv_sq_le_of_equalRevenue`).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Section 3.2: (C3.1) relaxed by `ln(1 + x/p) ≥ ln(1 + x)/p` and restricted to the prices `p = vₖ`.
