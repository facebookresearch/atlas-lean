# UNSPLITTABLE FLOW is NP-complete

The decision problem [UNSPLITTABLE FLOW](unsplittable-flow-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSPLITTABLE FLOW belongs to NP](unsplittable-flow-mem-np.md), and [SAT reduces to UNSPLITTABLE FLOW](sat-dec-poly-many-one-red-unsplittable-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unsplittable Flow Dec](unsplittable-flow-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSPLITTABLE FLOW belongs to NP](unsplittable-flow-mem-np.md)
- [SAT reduces to UNSPLITTABLE FLOW](sat-dec-poly-many-one-red-unsplittable-f.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. M. Kleinberg, "Single-source unsplittable flow", in *Proceedings of the 37th Annual Symposium on Foundations of Computer Science*, IEEE (1996), 68-77, doi:10.1109/SFCS.1996.548465 (the single-source unsplittable flow problem, "a natural, NP-hard generalization" of the single-source disjoint paths problem).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM UNSPLITTABLE FLOW.
