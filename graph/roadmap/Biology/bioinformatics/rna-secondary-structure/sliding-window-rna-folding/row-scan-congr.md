# Locality

**Locality** (the space bound of Theorem 3): row `i` reads the table of later rows only at
the entries `(i', j)` with `i < i' ≤ j < i + c`, so two tables that agree there give the same
row. For `c ≤ L` these entries lie in the `L - 1` rows below row `i`, so only an `L × L` block
of the band has to be kept while row `i` is computed.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive windows folding problem", Theorem 3 and its proof.
