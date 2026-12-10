# Provisional value

**Provisional value** of entry `(i, j)` (line 4 of the source's pseudo-code): the least of
`V(i, k) + T(k + 1, j)` over the indices `k` in the candidate list `cl`, reading the entries
`T(k + 1, j)` of later rows from the table `T` (`⊤` for an empty list).

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "An O(NL) algorithm for the consecutive windows folding problem", Algorithm, line 4.
