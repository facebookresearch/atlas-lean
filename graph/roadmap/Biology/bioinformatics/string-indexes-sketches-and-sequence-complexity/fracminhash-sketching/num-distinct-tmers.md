# Number of distinct `t`-mers

For a string `s` of length `n` and a length `t`, it is the
number of distinct `t`-mers of `s`, the cardinality of `tmerSet s t`. For a context `c` of
`w + k` characters, `numDistinctTmers c k` is the number `u(c)` of distinct `k`-mers among the
`w + 1` `k`-mers of `c`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 (`u(c)`). https://doi.org/10.1093/bioinformatics/btab313
