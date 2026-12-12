# Reserve Receipt eq ite

With at least one bidder and a reserve `r ≥ 0`,
`reserveReceipt r b = if r ≤ highestBid b then max r (secondHighestBid b) else 0`: the item
sells when some bid reaches the reserve (a bid equal to the reserve sells), at the larger of the
reserve and the second-highest bid.
