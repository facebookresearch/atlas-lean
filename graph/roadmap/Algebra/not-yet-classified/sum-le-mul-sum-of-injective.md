# Weighted Finite Injection

If `D` is injective, `sourceWeight a ≤ C · targetWeight (D a)` for all `a`, and
`C · targetWeight b ≥ 0` for every `b` outside the range of `D`, then
`∑ a, sourceWeight a ≤ C · ∑ b, targetWeight b`. The constant `C` may be negative; the case
`C ≥ 0` and `targetWeight ≥ 0` is a special case. A specialization of
`Finset.sum_le_sum_of_injOn`.
