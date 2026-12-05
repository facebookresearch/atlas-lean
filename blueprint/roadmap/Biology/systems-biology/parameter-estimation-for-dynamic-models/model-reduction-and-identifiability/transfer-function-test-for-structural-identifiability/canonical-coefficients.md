# Canonical Coefficients

A fixed block of canonical coefficients: numerator coefficients of
degrees `0, …, n`, then monic-denominator coefficients of degrees `0, …, n`.
`RatFunc.num` and `RatFunc.denom` cancel common factors, including for zero
entries; zero padding preserves the block length `2 * (n + 1)`.
