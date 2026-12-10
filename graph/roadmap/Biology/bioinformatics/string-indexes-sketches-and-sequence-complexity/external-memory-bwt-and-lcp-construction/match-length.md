# Matched prefix length of a read

`matchLength G r = lcp r.word (G.drop r.start)`: the
length of the longest common prefix of the read and the suffix of `G` after its first `r.start`
letters.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (the symbols of a read before its first difference).
