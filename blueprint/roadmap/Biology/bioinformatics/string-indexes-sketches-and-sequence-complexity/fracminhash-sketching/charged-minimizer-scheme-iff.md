# Charged contexts of a minimizer

For `w ≥ 1`, an order `ord` on `k`-mers and a context
`c` of `w + k` characters with first window `W` and second window `W'`, the context is charged
for the minimizer `minimizerScheme hw ord` if and only if the minimizer selects the first `k`-mer
of `W` (`minimizerScheme hw ord W = 0`) or the last `k`-mer of `W'`
(`minimizerScheme hw ord W' = w - 1`). The order may have ties; they go to the leftmost `k`-mer.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers", *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.1, Definition 3 and Lemma 1. https://doi.org/10.1093/bioinformatics/btaa472
