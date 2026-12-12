# BUSseq parameters

For `B` batches, `K` cell types, `G` genes and `n b` cells in batch `b`
(indices start at `0`, so the source's first batch, cell type and cell are index `0`):
cell-type proportions `π b k` (nonnegative, summing to one in each batch), baseline log expression
`α g`, cell-type effects `β g k`, location batch effects `ν b g`, cell size factors `δ b i`,
overdispersions `φ b g > 0`, and dropout intercepts `γ₀ b` and log-odds ratios `γ₁ b` (all
real). The baseline constraints of the source fix the first cell type, `β g 0 = 0`, the first
(reference) batch, `ν 0 g = 0`, and the first cell of every batch, `δ b 0 = 0`, each required only
when that index exists (`K ≥ 1`, `B ≥ 1`, `n b ≥ 1`). A batch may have no cells (`n b = 0`).

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
