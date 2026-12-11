# Revenue Curve le representation

For a regular probability law on `[0, ∞)` and `s ∈ [0, 1]`,
`R s ≤ r₀ · 1[0 < s] + ∫_0^s R'`. Both sides are `0` at `s = 0`, and they are equal for
`0 < s < 1` (`eq_limitAtZero_add_integral`). At `s = 1` the statement is the inequality
`le_limitAtZero_add_integral_one`, which holds for every curve that is concave and nonnegative on
`(0, 1]`. The strict example for a general concave curve does not assert a drop for the raw
revenue curve of a value law.
