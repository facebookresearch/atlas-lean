# Run subsequences of a given length through all subsequences

For a string
`S : List α` and a number `k : ℕ`, `S` has a run subsequence of length `k` exactly when some
member `R` of `S.sublists` (the list of all subsequences of `S`) is a run string with
`R.length = k`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Problem Definition.
