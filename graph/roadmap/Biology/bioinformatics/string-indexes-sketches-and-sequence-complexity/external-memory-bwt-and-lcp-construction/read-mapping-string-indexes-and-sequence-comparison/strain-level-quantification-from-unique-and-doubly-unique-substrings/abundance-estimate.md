# Abundance estimate from unique L-mers

For `n` reads `x` and a sample index `i`,
`p̂_i = c_i / (q_i * n)` with `c_i = assignedReads L G s x i` and
`q_i = uniqueFraction L G (s i)`; it is `0` when `q_i * n = 0`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1, parts (ii) and (iii) (`p̂_i = c_i / q_i n`).
