# Reads assigned to a sample genome

For reads `x : Fin n → ι × ℕ`, where the read `x t`
is `lmer L (G (s (x t).1)) (x t).2`, and a sample index `i`, this is the number of reads `t`
whose `L`-mer is unique to `G (s i)`, written `c_i` in the source.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (`c_i`, the number of reads assigned to `s_i`).
