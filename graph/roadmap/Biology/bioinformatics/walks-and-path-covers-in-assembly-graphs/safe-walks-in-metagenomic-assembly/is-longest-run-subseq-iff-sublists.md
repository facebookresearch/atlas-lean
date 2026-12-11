# Longest run subsequences through all subsequences

For strings `R S : List α`, `R` is
a longest run subsequence of `S` exactly when `R` is a run subsequence of `S` and every
member `R'` of `S.sublists` (the list of all subsequences of `S`) that is a run string has
`R'.length ≤ R.length`.

## Sources

- S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Problem 1.
