# Selected positions are counted by charged contexts

For a forward sampling scheme `f`
and a string `s` of length `m + (w + k - 1)`, the number of distinct positions that `f` selects
in the windows of `s` is the number of charged contexts of `s` plus `1`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 2. https://doi.org/10.1093/bioinformatics/btab313
