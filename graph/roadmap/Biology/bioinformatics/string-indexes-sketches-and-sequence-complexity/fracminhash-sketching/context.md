# Context of a string at a start

For a string `s` of length `m + (w + k - 1)` and a start
`i < m`, the context `c_i` is the substring `s[i..i+w+k)` of `w + k` characters, the map
`j ↦ s (i + j)`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Definition 4. https://doi.org/10.1093/bioinformatics/btab313
