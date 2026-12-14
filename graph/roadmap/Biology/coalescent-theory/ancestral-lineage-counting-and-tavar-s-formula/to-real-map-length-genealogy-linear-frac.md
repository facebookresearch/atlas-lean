# `N_T` is geometric

Let `0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, and keep each tip with
probability `y > 0`. Given that a tip of generation `T` is kept, the number of kept tips is `n ≥ 1`
with probability `P(H > T) P(H ≤ T) ^ (n - 1)`, where `P(H > T)` stands for `cppTail p r y T` and
`P(H ≤ T)` for `1 - cppTail p r y T`: the masses of the geometric law on `{1, 2, …}` with failure
probability `P(H ≤ T)`.
