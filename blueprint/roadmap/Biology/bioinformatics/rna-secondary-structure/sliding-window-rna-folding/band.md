# The `L`-wide band

**The `L`-wide band** of a sequence of length `N`, filled in decreasing row order: after
`r` rows, rows `N - 1, …, N - r` hold their entries `(i, j)` with `i ≤ j < i + min L (N - i)`,
each row computed by `rowScan` from the rows below it (other entries are `⊤`).

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive windows folding problem", Algorithm, lines 1–7.
