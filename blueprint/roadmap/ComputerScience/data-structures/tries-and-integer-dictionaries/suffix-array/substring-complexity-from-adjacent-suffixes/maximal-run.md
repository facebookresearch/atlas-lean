# Maximal Run

The nonempty half-open interval `[a, b)` is a maximal run in `ds` at positive threshold
`k`: `a < b ≤ ds.length`, every edge in the interval is at least `k`, and each immediate neighbor,
if present, is below `k`. For an LCP array these edges join the suffix rows from `a` through `b`,
both included. At `k = 0` the predicate is false.
