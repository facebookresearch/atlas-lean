# The L-mer of a genome at an offset

For a genome `g : List β`, a length `L` and an
offset `j`, `lmer L g j = (g.drop j).take L`, the letters of `g` at the positions
`j, …, j + L - 1` (zero-based); it has `min L (g.length - j)` letters.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique substrings—the error free case”, Theorem 1 (a read of length `L` sampled at a position of a genome).
