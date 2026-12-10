# Witness Tail

The real formula `1 - (F t ^ (N + 1) + (N + 1) (1 - F t) F t ^ N)` with
`F = witnessCDFFun N`. At nonnegative thresholds `t` it is the probability that the second-highest
bid of `witness N` exceeds `t` (`pi_witness_lt_secondHighestBid`). At a negative threshold with
one bidder (`N = 0`) it is `0`, while the second-highest bid, which is then `0`, exceeds `t` with
probability `1`.
