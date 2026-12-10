# A kernel of at most k² symbols for longest run subsequence

For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ`, write `(S', k') = lrsKernel S k`. Then `S`
has a run subsequence of length `k` exactly when `S'` has a run subsequence of length `k'`;
moreover `S'` is a string of at most `k²` symbols, `S'.length ≤ k ^ 2` (a count of symbols, not
a length in bits), and `k' ≤ k`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Observation 6 and its proof.
