# Number of offsets holding a unique L-mer

For reference genomes `G` and an index `k`,
the number of offsets `j < numLmers L (G k)` such that `lmer L (G k) j` is unique to `G k`; equal
`L`-mers at different offsets are counted once per offset.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the unique `L`-mers on `s_i`).
