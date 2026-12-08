# MULTIPLE CHOICE BRANCHING ON STRONGLY CONNECTED DIGRAPHS WITH EQUAL WEIGHTS is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a strongly connected directed graph on $\{0, \dots, n - 1\}$ whose arcs all have the same positive weight, a partition of its arcs into classes and a positive integer $K$, decide whether some set of arcs of total weight at least $K$ is a branching (no directed cycle and no two arcs entering the same vertex) containing at most one arc from each class.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP](multiple-choice-branching-strongly-conne-2.md), and [3SAT reduces to MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights](sat3-dec-poly-many-one-red-multiple-choi.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPLE CHOICE BRANCHING ON STRONGLY CONNECTED DIGRAPHS WITH EQUAL WEIGHTS as a decision problem](multiple-choice-branching-strongly-connected-equal-weights-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP](multiple-choice-branching-strongly-conne-2.md)
- [3SAT reduces to MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights](sat3-dec-poly-many-one-red-multiple-choi.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE BRANCHING, p. 208, comment: "Remains NP-complete even if G is strongly connected and all weights are equal" (the entry's reference is [Garey and Johnson, ——], unpublished; transformation from 3SAT).
