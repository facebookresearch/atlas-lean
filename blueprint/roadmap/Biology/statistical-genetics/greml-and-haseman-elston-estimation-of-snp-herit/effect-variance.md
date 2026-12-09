# Effect Variance

Per-SNP effect variance for centered, unscaled genotypes: for SNP `k`,
`σgSq * w k / ((∑ l, w l) * (2 * p k * (1 - p k)))`, the total genetic variance component
`σgSq` times the normalized weight `w k / ∑ l, w l` times `[2 p_k (1 - p_k)]⁻¹` (the `α = -1`
convention). No hypothesis is imposed; with `x / 0 = 0` the value is `0` when the total weight
or `2 p_k (1 - p_k)` is `0`. Used for frequencies in `(0, 1)` and nonnegative weights with
positive total weight.

## Sources

- Speed et al. (2012); Evans et al. (2018).
