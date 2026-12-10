# Aggregated P-value of a gene

For observed P-values `p v : Fin (T.obs v) → ℝ` of each
gene `v`, `orderStatisticPValue (p v) ⟨T.rank, _⟩`: the binomial upper tail
`binomTail (T.obs v) (T.rank + 1)` at the `(T.rank + 1)`-th smallest observed P-value of `v`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (each gene is assigned an overall P-value given by the ith order statistic, Eq. (2)).
