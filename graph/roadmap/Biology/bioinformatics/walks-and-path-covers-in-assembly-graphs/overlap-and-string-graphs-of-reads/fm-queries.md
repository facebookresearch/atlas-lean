# String queries answered by the FM-index

Given only the last column `L` of the
Burrows–Wheeler matrix (the FM-index), each query is a backward search (`backwardSearch`):
`substr ω` is the width of the `ω`-interval, `pref ω` that of the `⊥ω`-interval, `suff ω` that of
the `ω⊥`-interval, and `listpref ω` lists the rows of the `⊥ω`-interval, which identify the reads
with prefix `ω`. Backward search on `c :: P` takes one step from its value on `P`: two `rank`
lookups and one `countLess` lookup, which take constant time with the rank directories of the
FM-index.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (`ω`-intervals and backward extensions in the FM-index) and Section 4 (answering `pref`, `suff`, `substr` and `listpref` from the intervals of `ω`, `$ω` and `ω$`).
