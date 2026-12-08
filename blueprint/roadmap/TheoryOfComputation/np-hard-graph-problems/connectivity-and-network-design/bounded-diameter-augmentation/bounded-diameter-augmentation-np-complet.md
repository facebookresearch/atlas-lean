# BOUNDED DIAMETER AUGMENTATION is NP-complete

The BOUNDED DIAMETER AUGMENTATION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED DIAMETER AUGMENTATION belongs to NP](bounded-diameter-augmentation-mem-np.md), and [SAT reduces to BOUNDED DIAMETER AUGMENTATION](sat-dec-poly-many-one-red-bounded-diamet.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED DIAMETER AUGMENTATION as a decision problem](bounded-diameter-augmentation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED DIAMETER AUGMENTATION belongs to NP](bounded-diameter-augmentation-mem-np.md)
- [SAT reduces to BOUNDED DIAMETER AUGMENTATION](sat-dec-poly-many-one-red-bounded-diamet.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MINIMUM BOUNDED DIAMETER AUGMENTATION.
- C.-L. Li, S. T. McCormick and D. Simchi-Levi, "On the minimum-cardinality-bounded-diameter and the bounded-cardinality-minimum-diameter edge addition problems", Operations Research Letters 11 (1992), 303-308, doi:10.1016/0167-6377(92)90007-P.
