# Proportion of unique L-mers

For reference genomes `G` and an index `k`,
`uniqueFraction L G k = uniqueLmerCount L G k / numLmers L (G k)`, written `q` in the source; it
is `0` when `numLmers L (G k) = 0`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (`q_i`, the proportion of unique `L`-mers on `s_i`).
