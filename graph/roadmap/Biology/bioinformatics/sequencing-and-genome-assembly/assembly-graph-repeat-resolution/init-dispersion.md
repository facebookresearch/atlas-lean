# Initial dispersions

For `K` partitions with step `s = initStep K`, partition `k : Fin K`
(partition `k + 1` of the source) starts with the dispersion `s (k + 1)` in every genome if
`k + 1 ≤ K / 2` and `s (K - (k + 1) + 1)` otherwise.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (triangular initialization).
