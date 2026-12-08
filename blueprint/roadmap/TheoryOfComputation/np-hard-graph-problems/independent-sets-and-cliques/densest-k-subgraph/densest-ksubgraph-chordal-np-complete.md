# K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs is NP-complete

The K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs belongs to NP](densest-ksubgraph-chordal-mem-np.md), and [SAT reduces to K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs](sat-dec-poly-many-one-red-densest-ksubgr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs as a decision problem](densest-ksubgraph-chordal-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs belongs to NP](densest-ksubgraph-chordal-mem-np.md)
- [SAT reduces to K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs](sat-dec-poly-many-one-red-densest-ksubgr.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete Applied Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X (abstract: "it is shown that the k-cluster problem is NP-complete for both bipartite and chordal graphs").
