# EUCLIDEAN 2-MEANS is NP-complete

The decision problem [EUCLIDEAN 2-MEANS](euclidean-two-means-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EUCLIDEAN 2-MEANS belongs to NP](euclidean-two-means-mem-np.md), and [SAT reduces to EUCLIDEAN 2-MEANS](sat-dec-poly-many-one-red-euclidean-two.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Euclidean Two Means Dec](euclidean-two-means-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EUCLIDEAN 2-MEANS belongs to NP](euclidean-two-means-mem-np.md)
- [SAT reduces to EUCLIDEAN 2-MEANS](sat-dec-poly-many-one-red-euclidean-two.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Aloise, Deshpande, Hansen and Popat (2009).
