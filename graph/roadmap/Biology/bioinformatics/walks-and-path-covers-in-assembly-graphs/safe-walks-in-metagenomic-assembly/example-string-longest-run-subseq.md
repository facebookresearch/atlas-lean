# The unique longest run subsequence of abacaabbab

The string `aaaabbb` is a longest
run subsequence of `abacaabbab`. Every longest run subsequence `R` of `abacaabbab` equals `aaaabbb`,
does not contain the symbol `c`, and contains each symbol `x` of `abacaabbab` fewer times than
`abacaabbab` does: `R.count x < exampleString.count x`. So no run of an optimal run subsequence
of `abacaabbab` contains all occurrences of its symbol in `abacaabbab`, and the symbol `c` of
`abacaabbab` occurs in no optimal run subsequence.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, the example after the problem definition.
