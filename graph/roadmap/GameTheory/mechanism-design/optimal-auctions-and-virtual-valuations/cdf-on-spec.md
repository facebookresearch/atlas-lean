# The six conditions for one buyer

Let `ν` be a probability law of a buyer of kind `k`, and
let `0 ≤ r < s` with every finite top of `k` below `r` or at least `s`. Then `G = k.cdfOn r` and
`g = k.cdfOn' r` satisfy the six conditions of `anonymousReserveRevenue_le_of_revenue_monotone`: `G`
is continuous on `[r, s]`; `G` has derivative `g x` at every `x ∈ (r, s)`; `x * g x ≤ 1 - G x`
there; `P(V ≤ x) = G x` there; and `P(V < r) = G r` and `P(V < s) = G s` at the ends.

The strict tail at `s` admits a top at `s`, where a bid equal to the reserve qualifies. A top at `r`
is excluded: for a point mass at `r`, `P(V < r) = 0` while `P(V ≤ x) = 1` just above `r`, so no
continuous `G` meets both conditions.
