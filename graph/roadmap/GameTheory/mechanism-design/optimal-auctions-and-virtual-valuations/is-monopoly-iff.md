# Monopoly price characterization

For a continuous concave revenue curve `r` on `[0, 1]`
with `0 ≤ r 0` and `0 ≤ r 1`, a real price `v` maximizes `p ↦ revenue r p` over all real prices `p`
iff `sellQuantile r v` maximizes `r` on `[0, 1]` and `r (sellQuantile r v) = v * sellQuantile r v`.

Not proved by this theorem itself (verified by concrete examples in the tests): neither right-hand
clause alone suffices — for `r(q) = q` at `v = 1/2`, `sellQuantile r (1/2) = 1` maximizes `r`
while `r(1) = 1 ≠ 1/2`; for `r(q) = q * (1 - q)` at `v = 3/4`, `sellQuantile r (3/4) = 1/4`
satisfies `r(1/4) = 3/16 = (3/4) * (1/4)` while `r(1/2) = 1/4 > 3/16` — and maximizing prices need
not be unique (`r(q) = min (2 * q) 1` earns `1` at every `v ∈ [1, 2]`).
