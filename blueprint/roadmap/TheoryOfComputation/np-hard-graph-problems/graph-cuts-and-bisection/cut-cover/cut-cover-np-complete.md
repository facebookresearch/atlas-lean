# CUT COVER is NP-complete

The decision problem CUT COVER belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CUT COVER belongs to NP](cut-cover-mem-np.md), and [SAT reduces to CUT COVER](sat-dec-poly-many-one-red-cut-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CUT COVER as a decision problem](cut-cover-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CUT COVER belongs to NP](cut-cover-mem-np.md)
- [SAT reduces to CUT COVER](sat-dec-poly-many-one-red-cut-cover.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Motwani and J. Naor, "On exact and approximate cut covers of graphs", Technical Note STAN-CS-TN-94-11, Department of Computer Science, Stanford University (1994), Theorem 2.1.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), MINIMUM CUT COVER (citing Motwani and Naor).
- R. Loulou, "Minimal cut cover of a graph with an application to the testing of electronic boards", Operations Research Letters 12 (1992), 301-305, doi:10.1016/0167-6377(92)90089-L (introduces the problem).
