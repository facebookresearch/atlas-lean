# Least squares, ridge and lasso regression

For any real `m × K` design matrix `A` with finite `K` and any real response `y`, some
`u ≥ 0` minimizes `rss A y u = ∑ j, (y j − ∑ k, A j k * u k)²` among all `u ≥ 0`.
Neither full rank, nonzero columns, a bound on the coefficients, nor uniqueness is required.
