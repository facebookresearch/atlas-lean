# The U-k-Flow Routing problem

On a bitstring `x` and a parameter `k`, the answer is true
exactly when `x` decodes, under the canonical bitstring encoding, to a triple of a network
`(s, t, A)` and lists `U` and `w` of natural numbers such that the arcs of `A` form an `s`–`t` DAG,
`w` has length `k`, every entry of `w` is an entry of `U`, and the weights `w` (the `j`-th path
weighted by the `j`-th entry) have paths for the flow `arcFlow A`. A bitstring that decodes to no
such triple is answered false.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Routing, parameterized by `k`.
