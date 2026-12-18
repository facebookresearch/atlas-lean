# Allocation at quantile `q`

The Lebesgue measure of the levels `u ∈ (0, 1]` with
`q < levelProb μ Q u`, defined for every measure and every `Q`. Only levels in `(0, 1]` are
counted, so it lies in `[0, 1]`; it is not the rearrangement of an arbitrary allocation: for the
probability law `δ₀` and `Q ≡ 2` it is `1`, not `2`, at every `q ∈ (0, 1)`. For a probability law
on `[0, ∞)` and a mechanism incentive compatible at every type and report in `[0, ∞)` with
`Q ∈ [0, 1]` there, it is `Q (quantilePrice μ q)` at almost every `q ∈ (0, 1]`; that allocation
is nonincreasing on `(0, 1]` (`quantileAlloc_ae_eq`); this is the allocation in quantile space.
