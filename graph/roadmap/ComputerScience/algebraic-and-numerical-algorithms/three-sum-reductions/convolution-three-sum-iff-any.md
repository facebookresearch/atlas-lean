# Exhaustive search for Convolution-3SUM

For three integer arrays of common length `n`,
searching all ordered pairs of zero-based indices, rejecting pairs with `i + j ≥ n` and checking
`X[i] + Y[j] = Z[i + j]` for the rest, returns `true` exactly when the predicate holds.
