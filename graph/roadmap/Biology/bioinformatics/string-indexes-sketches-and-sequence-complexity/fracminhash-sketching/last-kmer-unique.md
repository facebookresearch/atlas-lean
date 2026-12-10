# Last `k`-mer occurring once

For a context `c` of `w + k` characters, its last `k`-mer
`c[w..w+k)` occurs only once in `c`: no start `x ≤ w` other than `w` has
`c[x..x+k) = c[w..w+k)`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Sequence-specific minimizers via polar sets", *Bioinformatics* 37 (Supplement 1) (2021) i187–i195, Section 2.2.3, Lemma 4 ("the last `k`-mer in the context is unique"). https://doi.org/10.1093/bioinformatics/btab313
