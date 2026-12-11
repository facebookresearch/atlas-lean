# An identity with one free entry

For real numbers `F i` with `F j = 1` for every `j ≠ i₀`,
`∏ i, F i + ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j = 1`: the product is `F i₀` and the sum is
`1 - F i₀`.

For independent bids and a nonnegative level `t`, put `F i = P(V_i ≤ t)`. If every bid other than
`i₀` is at most `t` almost surely, at most one exceeds `t` almost surely. The second-highest bid
therefore exceeds `t` with probability zero (`pi_lt_secondHighestBid_eq_zero_of_lt_tops`).
This holds at the one level `t`: profiles whose second-highest bid exceeds `t` may exist, but they
form a null set, and the second-highest bid can exceed lower levels.
