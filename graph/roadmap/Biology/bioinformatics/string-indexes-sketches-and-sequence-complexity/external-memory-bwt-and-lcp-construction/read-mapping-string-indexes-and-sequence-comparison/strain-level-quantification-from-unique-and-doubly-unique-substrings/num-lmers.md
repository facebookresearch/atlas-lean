# Number of L-mers of a genome

For a genome `g` and a length `L`,
`numLmers L g = g.length + 1 - L` with natural subtraction, written `n^L` in the source; it is
`0` when `L > g.length`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique substrings—the error free case”, Theorem 1 (`n_i^L`, the total number of `L`-mers on `s_i`).
