# NP-hardness and alphabet-size tractability of longest run subsequence

The decision
problem `lrsDec`, which accepts the bitstrings that decode to a pair `(S, k)` of a string
`S : List ℕ` and a number `k : ℕ` such that `S` has a run subsequence of length `k`, is NP-hard
(`Cslib.Complexity.NPHard`: every decision problem in NP has a polynomial-time many-one
reduction to `lrsDec`). Moreover LRS is fixed-parameter tractable with the number
`S.toFinset.card` of distinct symbols of the input string `S` as parameter: there are a
computable function `f : ℕ → ℕ` and a polynomial-time computable function `A` (`IsPolyTime`)
from pairs of bitstrings to booleans such that, for every string `S : List ℕ` and every
`k : ℕ`, `A (bitEncode (S, k), List.replicate (f S.toFinset.card) true)` equals
`decide (HasRunSubseqOfLength S k)`. This is the padded form of fixed-parameter time of
`FPTTime`, with the bitstring `bitEncode (S, k)` and the parameter `S.toFinset.card`.

The decision version dLRS of Schrinner et al. asks for a run subsequence of length at least
`k`; by `hasRunSubseqOfLength_iff_exists_le` this is the same question.

## Sources

- S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Theorem 1 (dLRS is NP-complete) and Section 4.3 (dynamic program, fixed-parameter tractable in the alphabet size); R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 1.
