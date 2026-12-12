# Specific density on a string

For a sampling scheme `f` and a string `s` of length
`|s| = m + (w + k - 1)`, it is the number `selectedCount f s` of distinct selected positions
divided by `|s|`. For the empty string Lean's convention `x / 0 = 0` gives `0`. Unlike
`particularDensity`, which divides the same number by the `m + w` `k`-mers of `s`, it divides by
the length of `s`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.1 ("the number of selected positions over the length |S|"). https://doi.org/10.1093/bioinformatics/btab313
