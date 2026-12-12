# Expected subnetwork scores decrease with size

Under the hypotheses of
`integral_subnetworkScore` (for every gene, measurable, mutually independent P-values that are
uniform on `[0, 1]`), let `a < 1` and `0 < τ < e⁻¹`. Then for finite sets `U` and `U'` of genes
with `|U| < |U'|`, the expected subnetwork score of `U'` is strictly smaller than that of `U`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (an appropriate choice of the FDR ensures a negative subnet score, which guarantees locality of the solution, as for local sequence alignments).
