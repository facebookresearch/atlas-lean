# Big Bid

The bid `r i + ∑ j, |b j| + 1` of bidder `i` against the rival bids `b`. When every reserve
is nonnegative (`0 ≤ r`) it wins (`bigBid_mem_winSet`). With a negative reserve it need not: for
reserves `(-10, 0)` and bids `(0, 1)` it is `-8`, and bidder `0` loses with it.
