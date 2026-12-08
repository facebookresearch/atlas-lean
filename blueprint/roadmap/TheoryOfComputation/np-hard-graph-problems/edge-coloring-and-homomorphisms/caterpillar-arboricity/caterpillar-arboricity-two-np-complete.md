# CATERPILLAR ARBORICITY AT MOST 2 is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether the edges of $G$ can be split into two caterpillar forests, forests in which every tree has a path that every vertex of the tree lies on or is adjacent to.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CATERPILLAR ARBORICITY AT MOST 2 belongs to NP](caterpillar-arboricity-two-mem-np.md), and [SAT reduces to CATERPILLAR ARBORICITY AT MOST 2](sat-dec-poly-many-one-red-caterpillar-ar.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CATERPILLAR ARBORICITY AT MOST 2 as a decision problem](caterpillar-arboricity-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CATERPILLAR ARBORICITY AT MOST 2 belongs to NP](caterpillar-arboricity-two-mem-np.md)
- [SAT reduces to CATERPILLAR ARBORICITY AT MOST 2](sat-dec-poly-many-one-red-caterpillar-ar.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. C. Shermer, "On rectangle visibility graphs III. External visibility and complexity", Proceedings of the 8th Canadian Conference on Computational Geometry (CCCG '96), Ottawa (1996), 234-239 (Section 1: definitions of caterpillars, caterpillar forests and caterpillar arboricity; Theorem 3.2: "Caterpillar Arboricity 2 is NP-complete").
- ISGCI (Information System on Graph Classes and their Inclusions), class "caterpillar arboricity <= 2" (gc_732), problem Recognition, NP-complete, citing Shermer.
