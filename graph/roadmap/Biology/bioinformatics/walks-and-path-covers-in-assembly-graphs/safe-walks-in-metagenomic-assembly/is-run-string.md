# Run strings

A string `R : List α` is a run string when it has at most one `a`-run for
every symbol `a`: for all `i j i' j' : ℕ`, if `IsRunAt R a i j` and `IsRunAt R a i' j'`, then
`i = i'` and `j = j'`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Problem Definition (a run subsequence contains at most one run for each symbol).
