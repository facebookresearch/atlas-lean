# Expected node score under the null hypothesis

Let `X v j` (for genes `v` and
`j < T.obs v`) be real random variables on a measure space `(Ω, μ)`, and let `v` be a gene whose
P-values `X v 0, …, X v (T.obs v - 1)` are measurable, mutually independent, and each have the
uniform law `volume.restrict [0, 1]`. Then for every shape parameter `a` and threshold `τ`, the
expected node score of `v` is `(1 - a)(1 + log τ)`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Sections 3.1.1–3.1.2 (P-values are uniform under the null hypothesis, and the expectation of the network score scales linearly with network size).
