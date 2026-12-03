# Evaluate

Apply `weightedPass` to the scanned gaps and to the block lengths of `P` and `Q`. From
the gap sum subtract each input sum, `Q` first and then `P`, and divide by `ln 2`. Return
these two values and the total entry count of the three passes. For `n > 0` the values are
`H(P | Q)` and `H(Q | P)` for block labels at one uniform position. For `n = 0`, `ret` is
`(0, 0)` and `time` is zero; there is no uniform-position law. Here `time` counts only
`negMulLog` contributions. `scan_cost` counts comparisons and advances separately. Neither
count measures bit complexity.
