# Anonymous Receipt le sum anonymous Reserve pay

For every real price `p` and every bid profile, posting `p` collects at most the total
payment of `anonymousReserve n p`. This rule replaces bids below `p` by `-1` before choosing the
winner and computing the price. For `p ≥ 0` it is the usual eager auction with common reserve `p`;
for negative `p`, replacing a bid can differ from discarding it.
