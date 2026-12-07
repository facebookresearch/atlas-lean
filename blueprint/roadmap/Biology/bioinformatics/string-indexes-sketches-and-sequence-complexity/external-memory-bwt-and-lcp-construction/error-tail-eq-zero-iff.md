# Error tail of an exactly matching read

`errorTail G r = 0` exactly when the read is a
prefix of `G.drop r.start`, that is, when it equals the substring of `G` at its aligned
position.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 2 (`d = 0` for a substring without differences).
