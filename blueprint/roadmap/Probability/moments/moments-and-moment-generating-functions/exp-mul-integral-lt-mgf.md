# Strict Jensen inequality for the moment-generating function

Let `μ` be a probability
measure and `X` an integrable real random variable that is not `μ`-almost everywhere equal to a
constant. If `t ≠ 0` and `exp (t X)` is integrable, then `exp (t E[X]) < mgf X μ t`.

## Sources

- derived here from Mathlib's strict Jensen inequality `StrictConvexOn.ae_eq_const_or_map_average_lt`, applied to the strictly convex function `exp` and the random variable `t X`.
