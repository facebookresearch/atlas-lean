# Run strings are the strings with contiguous occurrences

For every string `R : List α`,
`R` has at most one `a`-run for every symbol `a` exactly when, for all positions
`i < j < l < R.length` with `R[i]? = R[l]?`, also `R[j]? = R[i]?`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Problem Definition; S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Problem 1.
