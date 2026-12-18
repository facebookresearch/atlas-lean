# A run subsequence of length k from k distinct symbols

For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ` such that `S` has at least `k` distinct
symbols (`k ≤ S.toFinset.card`), the string `S` has a run subsequence of length `k`.

(The proof constructs the run subsequence `S.dedup.take k`, made of one occurrence of each of
`k` distinct symbols of `S`.)

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, proof of Observation 6.
