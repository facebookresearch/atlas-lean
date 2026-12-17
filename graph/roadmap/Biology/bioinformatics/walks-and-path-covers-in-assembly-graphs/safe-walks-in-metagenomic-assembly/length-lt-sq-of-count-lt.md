# Length bound for strings with few and rare symbols

For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ`, if every symbol `a` of `S` has
`S.count a < k` and `S` has fewer than `k` distinct symbols (`S.toFinset.card < k`), then
`S.length < k ^ 2`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, proof of Observation 6.
