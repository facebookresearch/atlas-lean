# Trace-back label

**Trace-back label** of entry `(i, j)`, the information the source stores with each entry:
`none` when `W(i, j) = V(i, j)` (the closed term), and otherwise the first index `k` of the
candidate list of row `i` before column `j` with `W(i, j) = V(i, k) + W(k + 1, j)`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive windows folding problem" (trace-back paragraph after Theorem 3).
