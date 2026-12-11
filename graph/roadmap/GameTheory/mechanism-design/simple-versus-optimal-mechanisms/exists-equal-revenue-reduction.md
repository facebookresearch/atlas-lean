# Lemma 11 (finite form)

A sorted triangular list with anonymous revenue at most `1`
either has `seqRevenueList` at most `1`, or one unit of it can be charged to the limiting
triangular law `TRI(∞)` with CDF `x ↦ x/(1+x)` for `x ≥ 0` and `0` below: there is a sorted list
`L'` with `seqRevenueList L ≤ 1 + seqRevenueList L'` such that `L'` together with `TRI(∞)` still
has anonymous revenue at most `1` at every price `x > 0`. The source states the anonymous
constraint for prices in `(1, ∞)`; for a `Valid` list it holds at every price in `(0, 1]` anyway.

This corrects two points of the proof of Lemma 11 in Appendix C.3 of Jin, Lu, Tang and Xiao.
Its first revenue comparison is printed in the reverse direction; the argument needs the one
proved here, in which the objective does not decrease. Its range of prices where only `TRI(∞)`
counts includes the split buyer's value, where that buyer still accepts because a tie buys;
here only prices strictly above that value see `TRI(∞)` alone. The client test checks both
points on the list `[(2, 2/5), (1, 1/2)]`.
