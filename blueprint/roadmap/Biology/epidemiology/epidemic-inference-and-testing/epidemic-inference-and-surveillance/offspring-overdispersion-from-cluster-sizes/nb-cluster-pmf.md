# Nb Cluster Pmf

The finite cluster-size formula for negative-binomial offspring of mean `R₀` and
dispersion `k`, with `s` imported cases and total size `x`: for `x ≥ s` it is
$\frac{ks}{kx+x-s}\binom{kx+x-s}{x-s}\frac{(R_0/k)^{x-s}}{(1+R_0/k)^{kx+x-s}}$,
with the generalized binomial coefficient (real upper argument), and it is `0` for `x < s`.
Read as the probability that a cluster started by `s` cases has total size `x`, founders
included, it requires `R₀ ≥ 0`, `k > 0`, and `s ≥ 1`.
