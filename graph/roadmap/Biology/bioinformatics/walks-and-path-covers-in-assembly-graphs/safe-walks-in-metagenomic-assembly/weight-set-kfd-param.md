# The U-k-Flow Decomposition problem

On a bitstring `x` and a parameter `k`, the answer is
true exactly when `x` decodes, under the canonical bitstring encoding, to a pair of a network
`(s, t, A)` and a list `U` of natural numbers such that the arcs of `A` form an `s`–`t` DAG whose
flow has a flow decomposition into `k` paths with weights in the set of entries of `U`. A bitstring
that decodes to no such pair is answered false.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Decomposition, parameterized by `k`.
