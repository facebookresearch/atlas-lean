# Uniform reserve-revenue bound from a grid

Let the values have probability laws `μ i`,
let `K > 0` and let `0 ≤ a 0 ≤ a 1 ≤ ⋯ ≤ a K` be a grid. Suppose that
* the second-highest value is almost surely at most `a K`;
* `D k` bounds the probability that the highest value is at least `a k`, for `k < K`, and
  `1 ≤ D 0`;
* `C m` bounds the probability that the second-highest value is strictly greater than `a m`, for
  `m < K`;
* every cell bound `a (k + 1) * D k + ∑_{k < m < K} (a (m + 1) - a m) * C m`, for `k < K`, is at
  most `A`.

Then the reserve auction earns at most `A` at every reserve `0 ≤ r ≤ a K`. For reserves above
`a K`, `integral_reserveReceipt_of_secondHighestBid_le` gives the revenue exactly.
