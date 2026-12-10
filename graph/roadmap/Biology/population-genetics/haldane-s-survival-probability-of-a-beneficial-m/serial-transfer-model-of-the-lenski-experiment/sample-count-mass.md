# Sample Count Mass

The multivariate-hypergeometric mass of drawing the offspring-count vector `ν` when sampling
`N` founders uniformly without replacement from family sizes `K₀`: the product of the binomial
terms `C(K₀ i, ν i)` over the total `(∑ i, K₀ i).choose N` when `∑ i, ν i = N`, else `0`. Real
division is totalized at `(∑ i, K₀ i).choose N = 0` (in particular when the total is below `N`,
where sampling is impossible); such family sizes carry zero mixture weight since some founder
has size `0`.
