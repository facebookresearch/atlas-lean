# Negatively scoring nodes

For `a < 1`, `0 < τ`, observed P-values `p` and a gene `v`
whose aggregated P-value is positive, `T.nodeScore a τ p v < 0` iff the aggregated P-value is
larger than `τ`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after Eq. (3): P-values larger than the threshold are assigned negative scores).
