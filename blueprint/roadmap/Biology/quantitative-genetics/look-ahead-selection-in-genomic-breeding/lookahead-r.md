# Lookahead R

The pair-change probability `R_l = (S - 2) / S * (1 - (1 - r_l)^(k - 2))` of the look-ahead
model, where `k = T - t` is the number of generations from the founder generation `t` to the
gamete-production generation `T - 1`. The exponent `k - 2` is truncated subtraction, so it is
zero for `k ≤ 2`, and then `R_l = 0`.
