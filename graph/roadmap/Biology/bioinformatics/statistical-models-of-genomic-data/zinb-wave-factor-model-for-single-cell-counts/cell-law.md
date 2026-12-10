# Cell law: a mixture over cell types

The mixture
`∑_k ENNReal.ofReal (π b k) • Measure.pi (fun g => P.entry b i g k)` on the count vectors
`(Y_{big})_g` of cell `i` of batch `b`: in the source's model the cell type is `k` with
probability `π b k` and, given the type, the genes are independent with laws `P.entry b i g k`.

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
