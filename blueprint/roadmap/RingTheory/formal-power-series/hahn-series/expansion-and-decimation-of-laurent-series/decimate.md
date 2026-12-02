# Decimation of Laurent series

For a semiring `K` and a positive natural number `p`
(`[NeZero p]`), `decimate K p` is the `K`-linear map of Laurent series over `K` that keeps only
the coefficients whose index is divisible by `p`, reindexed by division by `p`: the coefficient
of `X ^ k` in `decimate K p x` is the coefficient of `X ^ (p * k)` in `x`.
