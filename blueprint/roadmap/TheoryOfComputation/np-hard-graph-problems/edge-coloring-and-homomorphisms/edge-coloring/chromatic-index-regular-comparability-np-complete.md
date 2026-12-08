# CHROMATIC INDEX of k-regular comparability graphs is NP-complete for every fixed k ≥ 3

For every natural number $k \ge 3$, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops that is a comparability graph and in which every vertex has degree exactly $k$, decide whether the edges of $G$ can be colored with $k$ colors so that any two edges sharing an endpoint get different colors.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHROMATIC INDEX of k-regular comparability graphs belongs to NP for every fixed `k ≥ 3`](chromatic-index-regular-comparability-me.md), and [SAT reduces to CHROMATIC INDEX of k-regular comparability graphs for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-chromatic-inde.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHROMATIC INDEX of k-regular comparability graphs as a decision problem](chromatic-index-regular-comparability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHROMATIC INDEX of k-regular comparability graphs belongs to NP for every fixed `k ≥ 3`](chromatic-index-regular-comparability-me.md)
- [SAT reduces to CHROMATIC INDEX of k-regular comparability graphs for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-chromatic-inde.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Cai and J. A. Ellis, "NP-completeness of edge-colouring some restricted graphs", Discrete Applied Mathematics 30(1) (1991), 15-27, doi:10.1016/0166-218X(91)90010-T.
- restated in E. Galby, P. T. Lima, D. Paulusma and B. Ries, "Classifying k-Edge Colouring for H-free graphs", Information Processing Letters 146 (2019), 39-43, doi:10.1016/j.ipl.2019.02.006 (arXiv:1810.04379), Section 1.
