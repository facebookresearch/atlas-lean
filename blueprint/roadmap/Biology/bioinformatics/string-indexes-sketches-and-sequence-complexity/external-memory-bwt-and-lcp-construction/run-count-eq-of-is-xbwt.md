# XBWT run count for exactly matching grafted reads

Let `G` be a word over a linearly
ordered alphabet and `reads` a list of reads aligned to `G` such that every read is a prefix of
`G.drop r.start`, that is, equals the substring of `G` at its aligned position. Then every XBWT
`L` of `graftedTree G reads` has exactly as many runs as the Burrows–Wheeler transform of
`G.reverse` with its end-of-string symbol `⊥` deleted:
`runCount L = runCount ((bwt G.reverse).filter (· ≠ ⊥))`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 1 and its proof.
