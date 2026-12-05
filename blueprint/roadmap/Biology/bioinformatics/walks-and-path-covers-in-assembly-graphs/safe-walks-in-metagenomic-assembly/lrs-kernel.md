# Kernelization map for the solution length

For symbols with decidable equality, a string
`S : List α` and a number `k : ℕ`, `lrsKernel S k` is the pair `([], 0)` when some symbol `a` of
`S` has `k ≤ S.count a` or when `k ≤ S.toFinset.card`, and the pair `(S, k)` otherwise.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, proof of Observation 6.
