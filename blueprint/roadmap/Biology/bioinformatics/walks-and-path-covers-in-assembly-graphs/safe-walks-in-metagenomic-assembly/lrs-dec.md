# Longest run subsequence as a bitstring decision problem

Pairs `(S, k)` of a string
`S : List ℕ` and a number `k : ℕ` are read from bitstrings with the repository's canonical
bitstring decoding `bitDecode`. The decision problem `lrsDec` accepts a bitstring `x` when `x`
decodes to a pair `(S, k)` with `HasRunSubseqOfLength S k`, and rejects every other bitstring,
including those that do not decode.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Problem Definition (the problem Longest Run Subsequence).
