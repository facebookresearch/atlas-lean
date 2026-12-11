# The k-Flow Weight Assignment problem

On a bitstring `x`, the answer is true exactly when
`x` decodes, under the canonical bitstring encoding, to a pair of a network `(s, t, A)` and a list
`P` of lists of natural numbers such that the arcs of `A` form an `s`–`t` DAG and, for the arc
lists `p j : List (Fin A.length)` whose positions are the entries of the `j`-th list of `P`, the
family `p` has a weight assignment for the flow `arcFlow A`. A bitstring that decodes to no such
pair, or a list of `P` with an entry that is not a position of `A`, is answered false.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 7, problem k-Flow Weight Assignment.
