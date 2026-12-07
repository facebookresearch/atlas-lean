# Each `t`-mer is the smallest with the same probability

For a finite alphabet `α`, a
string `s` of length `n` with no repeated `t`-mer and a start `p` with `p + t ≤ n`, the leftmost
smallest `t`-mer of `s` under the order `randomOrder π` of a uniformly random permutation `π` of
the `t`-mers starts at `p` with probability `1 / (n + 1 - t)`, one over the number of `t`-mers
of `s`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Improved design and analysis of practical minimizers", *Bioinformatics* 36 (Supplement 1) (2020) i119–i127, Section 2.3.1, proof of Theorem 3. https://doi.org/10.1093/bioinformatics/btaa472
