# Initial centroids

For `K` partitions, partition `k : Fin K` (partition `k + 1` of the
source) starts with the centroid that is `true` in every genome if `k + 1 ≤ K / 2` and `false`
in every genome otherwise; this is its value in each genome.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular initialization).
