# Polynomial-time computability of the run-subsequence kernel

The map that sends a pair
`(S, k)` of a string `S : List ℕ` and a number `k : ℕ` to `lrsKernel S k` is polynomial-time
computable with respect to the canonical bitstring encodings (`IsPolyTime`). This is the
running-time part of the definition of a kernel; the equivalence of the instances and the
bounds `S'.length ≤ k ^ 2` and `k' ≤ k` on `(S', k') = lrsKernel S k` are `lrsKernel_spec`.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Parameterized Complexity (a kernel is a polynomial-time computable function) and Observation 6 with its proof.
