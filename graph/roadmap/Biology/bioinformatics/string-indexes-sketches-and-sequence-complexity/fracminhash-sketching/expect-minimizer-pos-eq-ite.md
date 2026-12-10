# Probability that a start holds the leftmost smallest `t`-mer

For a finite alphabet `α`,
a string `s` of length `n` and a start `p` with `p + t ≤ n`, let `u` be the number of distinct
`t`-mers of `s`. Under the order `randomOrder π` of a uniformly random permutation `π` of the
`t`-mers, the leftmost smallest `t`-mer of `s` starts at `p` with probability `1 / u` when the
`t`-mer `s[p..p+t)` occurs at no start `z < p`, and with probability `0` otherwise.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (each of the `u(c)` distinct `k`-mers is the smallest one with the same probability). https://doi.org/10.1093/bioinformatics/btab313
