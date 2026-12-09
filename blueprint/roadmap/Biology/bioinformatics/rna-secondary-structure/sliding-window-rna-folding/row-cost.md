# Operation count of a row

Column `j` costs one evaluation of `V(i, k) + T(k + 1, j)` for
each index `k` in the current candidate list, plus one comparison (and possibly one append).
`rowCost V T i c` adds this over the first `c` columns of row `i`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, proof of Theorem 3.
