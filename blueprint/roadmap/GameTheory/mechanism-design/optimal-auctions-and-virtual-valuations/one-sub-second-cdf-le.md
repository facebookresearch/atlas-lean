# One sub second CDF le

An inequality for real numbers: if `G i ≥ 0` and `t * g i ≤ 1 - G i` for every `i`, then
`1 - (∏ G i + ∑ i (1 - G i) ∏_{j ≠ i} G j) ≤ (1 - ∏ G i) - t ∑ i (∏_{j ≠ i} G j) g i`.
No bound `G i ≤ 1`, measure or derivative is involved. Applied to the CDF values
`G i = P(Vᵢ ≤ t)` of independent buyers at a price `t ≥ 0` and to derivatives `g i` of the CDFs
at `t`, the left side is the probability that the second-highest value exceeds `t`
(`toReal_pi_lt_secondHighestBid`) and the right side is the derivative of `t (1 - ∏ G i)`.
