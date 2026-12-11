# Monopoly reserves when every monopoly revenue is attained

For regular probability laws on
`[0, ∞)` whose revenue curves attain their suprema on `(0, 1]`, there are reserves `r i ≥ 0`, each a
monopoly price of bidder `i` (no posted price earns more from bidder `i` alone; the proof takes the
price at the largest maximizing quantile), such that every feasible mechanism (measurable allocation
probabilities in `[0, 1]` summing to at most `1`, integrable payments) that is interim incentive
compatible and individually rational at value `0` (the standard reading) earns, under the
independent laws `Measure.pi ν`, at most `2 · eagerReserveRevenue (Measure.pi ν) r`. The same `r`
serves every such mechanism. This packaged form supplies only the standard reading; for the other
readings, apply `integral_sum_payment_le_two_mul_eagerReserve_of_slices`, `…_carrier` or
`…_carrier_of_slices` to the largest maximizing quantiles from `exists_largest_maximizer`.
