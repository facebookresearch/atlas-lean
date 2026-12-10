# One buyer: every mechanism earns strictly less than `c` (carrier form)

For a single
buyer whose law is the shifted equal-revenue law of scale `c > 0`, let `S` carry the law. Every
mechanism with allocation `Q ∈ [0, 1]` on `S` (possibly randomized), incentive compatible for types
and reports in `S`, individually rational on `S` and with integrable payment `P` earns strictly
less than `c`. No measurability of `Q` is assumed.

From the virtual-revenue bound, expected payment is at most `c X₀ - c ∫_{(0, 1]} X`, with
quantile allocation `X` and `X₀ ≤ 1` the measure of the levels exceeded with positive probability.
If `X` vanishes on `(0, 1]`, then `X₀ = 0` and the payment is at most `0`. Otherwise
`X(q₀) > 0` for some `q₀ ∈ (0, 1]`; since `X` is nonincreasing, `∫_{(0, 1]} X ≥ q₀ X(q₀) > 0`.

This is a statement about one buyer, not a nonattainment claim for the finite triangular
buyers in Jin et al., Lemma 1.
