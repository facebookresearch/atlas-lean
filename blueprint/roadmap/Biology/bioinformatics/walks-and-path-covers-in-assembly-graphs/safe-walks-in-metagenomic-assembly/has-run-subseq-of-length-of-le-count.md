# A run subsequence of length k from a frequent symbol

For symbols with decidable
equality, a string `S : List α`, a symbol `a` and a number `k : ℕ` with `k ≤ S.count a`, the
string `S` has a run subsequence of length `k`.

(The proof constructs the run subsequence `List.replicate k a`.)

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, proof of Observation 6.
