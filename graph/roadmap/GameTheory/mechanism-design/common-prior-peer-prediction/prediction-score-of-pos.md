# Prediction Score of pos

If `freq k > 0` and `y k > 0` for every answer `k` (neither vector need be normalized), the
prediction score equals the real sum `∑ k, freq k * log (y k / freq k)`. This is an algebraic
identity; it is the source's prediction score only on the source's domain.
