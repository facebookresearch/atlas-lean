# One row of the band

**One row of the band** (lines 2–7 of the source's pseudo-code): after the first `c`
columns `j = i, …, i + c - 1` of row `i`, the candidate list (in increasing order) and the
entries of the row. Column `j` gets its provisional value; if `V(i, j)` is smaller, the entry
becomes `V(i, j)` and `j` is appended to the list. Later rows are read from `T`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive windows folding problem", Algorithm, lines 2–7.
