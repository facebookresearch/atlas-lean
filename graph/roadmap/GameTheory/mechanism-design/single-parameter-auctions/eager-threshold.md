# Eager threshold

The eager price at the profile where bidder `i` bids `bigBid r b i`
against `b`. When every reserve is nonnegative it is the price bidder `i` pays at every winning
bid (`price_eq_eagerThreshold`), and the winning set lies between the open and the closed ray
above it (`Ioi_subset_winSet`, `winSet_subset_Ici`). With a negative reserve it can differ from
that price: for reserves `(-10, 0)` and bids `(0, 1)` the threshold of bidder `0` is `0`, while
its winning bid `2` pays `1`.
