# BOXICITY AT MOST 2 is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether it is the intersection graph of a family of closed axis-parallel rectangles in the plane, one per vertex.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOXICITY AT MOST 2 belongs to NP](boxicity-two-mem-np.md), and [SAT reduces to BOXICITY AT MOST 2](sat-dec-poly-many-one-red-boxicity-two.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOXICITY AT MOST 2 as a decision problem](boxicity-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOXICITY AT MOST 2 belongs to NP](boxicity-two-mem-np.md)
- [SAT reduces to BOXICITY AT MOST 2](sat-dec-poly-many-one-red-boxicity-two.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kratochvíl, "A special planar satisfiability problem and a consequence of its NP-completeness", Discrete Applied Mathematics 52 (1994), 233-252, doi:10.1016/0166-218X(94)90143-0 (abstract: NP-completeness "of recognizing several classes of intersection graphs of geometric objects in the plane, including grid intersection graphs and graphs of boxicity two").
