# Cell-type contrasts are the same in every batch

For every batch `b`, cell `i`, gene `g`
and cell types `k`, `k'`, the difference of log means
`log μ_{bigk} - log μ_{bigk'} = β g k - β g k'` depends neither on the batch nor on the cell.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Results, “Valid experimental designs for scRNA-seq experiments”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
