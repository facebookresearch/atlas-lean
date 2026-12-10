# Expected subnetwork score under the null hypothesis

Let `X v j` (for genes `v` and
`j < T.obs v`) be real random variables on a measure space `(Ω, μ)` such that, for every gene `v`,
the P-values `X v 0, …, X v (T.obs v - 1)` are measurable, mutually independent, and each have
the uniform law `volume.restrict [0, 1]`. Then for every shape parameter `a`, threshold `τ` and
finite set `U` of genes, the expected subnetwork score of `U` is `|U| (1 - a)(1 + log τ)`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (under the null hypothesis the expectation of the network score scales linearly with network size).
