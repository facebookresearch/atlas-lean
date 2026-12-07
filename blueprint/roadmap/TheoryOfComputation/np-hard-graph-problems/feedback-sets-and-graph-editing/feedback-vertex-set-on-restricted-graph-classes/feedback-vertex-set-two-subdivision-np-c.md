# FEEDBACK VERTEX SET ON 2-SUBDIVISIONS is NP-complete

The decision problem FEEDBACK VERTEX SET ON 2-SUBDIVISIONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on 2-subdivision graphs belongs to NP](feedback-vertex-set-two-subdivision-mem.md), and [SAT reduces to FEEDBACK VERTEX SET on 2-subdivision graphs](sat-dec-poly-many-one-red-feedback-verte-15.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON 2-SUBDIVISIONS as a decision problem](feedback-vertex-set-two-subdivision-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on 2-subdivision graphs belongs to NP](feedback-vertex-set-two-subdivision-mem.md)
- [SAT reduces to FEEDBACK VERTEX SET on 2-subdivision graphs](sat-dec-poly-many-one-red-feedback-verte-15.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), pp. 191-192, problem [GT7] FEEDBACK VERTEX SET, comment: "The corresponding problem for undirected graphs is also NP-complete".
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_472` (2-subdivision, https://www.graphclasses.org/classes/gc_472.html), problem Feedback vertex set: NP-complete, with its note 1648 (communicated by P. Irzhavsky): the 2-subdivision of a graph has a feedback vertex set of size `k` iff the graph does.
