# Priority Queue Merge

An abstract mergeable priority queue: a
`toPQ : PriorityQueue Q α`, a binary `merge`, and proofs that
whenever `toPQ.invar q1` and `toPQ.invar q2`,
`toPQ.mset (merge q1 q2) = toPQ.mset q1 + toPQ.mset q2` and
`toPQ.invar (merge q1 q2)`. No merge clause is stated for
non-invariant inputs. (T. Nipkow (ed.), *Functional Data Structures
and Algorithms*, 2025, §14.1, Figure 14.2.)
