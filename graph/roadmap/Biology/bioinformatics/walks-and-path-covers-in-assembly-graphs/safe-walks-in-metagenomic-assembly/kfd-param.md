# The k-Flow Decomposition problem

On a bitstring `x` and a parameter `k`, the answer is
true exactly when `x` decodes, under the canonical bitstring encoding, to a network `(s, t, A)` such
that the arcs of `A` (the positions of `A`, with `arcTail A`, `arcHead A` and `arcFlow A`) form an
`s`–`t` DAG whose flow has a flow decomposition into at most `k` paths. A bitstring that decodes to
no network is answered false.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 1, problem k-Flow Decomposition, parameterized by `k`.
