# Correlated Draw

Return the value of the first accepted token in a shared enumeration. A value with
weight `w a` accepts exactly the tokens `(a, k)` with `k < w a`. For weights summing to
the positive denominator, an accepted token exists, so the default is never used.
