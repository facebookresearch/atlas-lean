# Lookahead R

The pair-change probability `R_l = (S - 2) / S * (1 - (1 - r_l)^(k - 2))`: the look-ahead
model's probability that the founder pair changes between adjacent loci over the `k - 2`
meioses after the first two, where `k = T - t` is the number of generations from
the founder generation `t` to the gamete-production generation `T - 1`. For
`k = 2` the exponent is zero, so `R_l = 0`.
