# BOUNDED TOLERANCE GRAPH RECOGNITION is NP-complete

The decision problem BOUNDED TOLERANCE GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED TOLERANCE GRAPH RECOGNITION belongs to NP](bounded-tolerance-graph-recognition-mem.md), and [SAT reduces to BOUNDED TOLERANCE GRAPH RECOGNITION](sat-dec-poly-many-one-red-bounded-tolera.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED TOLERANCE GRAPH RECOGNITION as a decision problem](bounded-tolerance-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED TOLERANCE GRAPH RECOGNITION belongs to NP](bounded-tolerance-graph-recognition-mem.md)
- [SAT reduces to BOUNDED TOLERANCE GRAPH RECOGNITION](sat-dec-poly-many-one-red-bounded-tolera.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. B. Mertzios, I. Sau and S. Zaks, "The recognition of tolerance and bounded tolerance graphs", SIAM Journal on Computing 40 (2011), 1234-1257, doi:10.1137/090780328 (arXiv:1001.3251; Section 1: the definitions of tolerance and bounded tolerance graphs, and "both recognition problems are NP-complete", membership in NP citing Hayward and Shamir).
