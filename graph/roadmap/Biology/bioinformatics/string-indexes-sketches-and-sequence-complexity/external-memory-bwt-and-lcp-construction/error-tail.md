# Error tail of a read

`errorTail G r = r.word.length - matchLength G r`: the number of
letters of the read from its first difference with `G` at the aligned position to its end.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (the distance from the first difference to the end of the substring).
