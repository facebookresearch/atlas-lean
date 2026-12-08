# CLUSTER DELETION is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a natural number $K$, decide whether deleting at most $K$ edges of $G$ makes it a vertex-disjoint union of cliques.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLUSTER DELETION belongs to NP](cluster-deletion-mem-np.md), and [SAT reduces to CLUSTER DELETION](sat-dec-poly-many-one-red-cluster-deleti.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLUSTER DELETION as a decision problem](cluster-deletion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLUSTER DELETION belongs to NP](cluster-deletion-mem-np.md)
- [SAT reduces to CLUSTER DELETION](sat-dec-poly-many-one-red-cluster-deleti.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Shamir, R. Sharan and D. Tsur, "Cluster graph modification problems", Discrete Applied Mathematics 144(1-2) (2004), 173-182, doi:10.1016/j.dam.2004.01.007 (Theorem 12; NP-completeness first shown by A. Natanzon, *Complexity and approximation of some graph modification problems*, Master's thesis, Tel Aviv University, 1999).
