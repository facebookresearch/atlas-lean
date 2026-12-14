# Repeated `k`-mers in a random context are rare

For an alphabet of size `σ ≥ 2`,
a real number `ε` and `k > (3 + ε) log_σ (w + 1)`, the probability that a uniformly random
context of `w + k` characters has a repeated `k`-mer is at most
`(w + 1) ^ (-(1 + ε))`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers", *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, Lemma 9 and proof of Theorem 3. https://doi.org/10.1093/bioinformatics/btaa472
