# Elastic Net

The elastic-net objective
`(1 / (2 |s|)) ∑ i ∈ s, (Y i - grex M w (X i)) ^ 2 + penalty * ((1 - α) / 2 * ∑ k, w k ^ 2 +
α * ∑ k, |w k|)` on a set `s` of reference individuals, with no intercept. For `s = ∅` the
data term is `0` (`x / 0 = 0`).
