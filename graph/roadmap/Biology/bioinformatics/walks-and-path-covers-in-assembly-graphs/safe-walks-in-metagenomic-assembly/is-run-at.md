# Runs of a symbol in a string

For a string `R : List α`, a symbol `a` and positions
`i j : ℕ` (counted from `0`), `IsRunAt R a i j` says that the positions `i, …, j - 1` form an
`a`-run of `R`: `i < j`, every position `t` with `i ≤ t < j` carries `a`, the position `i - 1`
does not carry `a` when `i ≠ 0`, and the position `j` does not carry `a`. Positions are read
with `R[t]?`, which is `none` for `t ≥ R.length`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Abstract (a run is a maximum substring of consecutive identical symbols) and Section 2, Problem Definition.
