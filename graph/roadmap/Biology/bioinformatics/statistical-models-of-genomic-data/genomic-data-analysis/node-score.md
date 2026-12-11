# Node score

For a shape parameter `a`, a threshold `τ` and observed P-values `p`, the
score `bumScore a τ x = (a - 1)(log x - log τ)` of the aggregated P-value
`x = T.aggregatedPValue p v` of gene `v`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2, Eq. (3) (the adjusted log likelihood ratio score of the aggregated P-values).
