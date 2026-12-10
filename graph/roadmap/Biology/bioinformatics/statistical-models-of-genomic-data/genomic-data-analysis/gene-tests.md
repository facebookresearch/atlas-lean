# Observed tests of the genes of a network

For a type `V` of genes (network nodes), the
number `obs v` of observed P-values of each gene `v` (missing tests are not counted) and a
`0`-based rank `rank` with `rank < obs v` for every gene; a gene is aggregated by its
`(rank + 1)`-th smallest observed P-value.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the ith order statistic of the P-values of each node, with n corrected for missing P-values).
