# BALANCED 2-INTERVAL GRAPH RECOGNITION is NP-complete

The decision problem BALANCED 2-INTERVAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALANCED 2-INTERVAL GRAPH RECOGNITION belongs to NP](balanced-two-interval-graph-recognition-4-2.md), and [SAT reduces to BALANCED 2-INTERVAL GRAPH RECOGNITION](sat-dec-poly-many-one-red-balanced-two-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BALANCED 2-INTERVAL GRAPH RECOGNITION as a decision problem](balanced-two-interval-graph-recognition-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BALANCED 2-INTERVAL GRAPH RECOGNITION belongs to NP](balanced-two-interval-graph-recognition-4-2.md)
- [SAT reduces to BALANCED 2-INTERVAL GRAPH RECOGNITION](sat-dec-poly-many-one-red-balanced-two-i.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Gambette and S. Vialette, "On restrictions of balanced 2-interval graphs", Graph-Theoretic Concepts in Computer Science (WG 2007), Lecture Notes in Computer Science 4769 (2007), 55-65, doi:10.1007/978-3-540-74839-7_6 (arXiv:0704.1571; Section 1: definitions of 2-interval and balanced 2-interval graphs; Theorem 1: "Recognizing balanced 2-interval graphs is an NP-complete problem").
- ISGCI, class "balanced 2-interval" (gc_876), problem Recognition, NP-complete.
