# Error tail of a read whose first `q` letters match

If `q ≤ |r.word|` and the first `q`
letters of the read agree with `G` at the aligned position,
`r.word.take q = (G.drop r.start).take q`, then `errorTail G r ≤ r.word.length - q`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (a first insertion, deletion or substitution after the first `q` letters).
