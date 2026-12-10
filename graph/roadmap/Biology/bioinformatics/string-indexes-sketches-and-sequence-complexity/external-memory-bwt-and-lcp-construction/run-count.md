# Number of runs of a word

`runCount l` is the number of maximal blocks of equal
consecutive letters of `l`: `runCount [] = 0`, and `runCount (a :: l)` is `runCount l` when `l`
starts with `a` and `runCount l + 1` otherwise.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 1 (a run is a maximal non-empty unary substring).
