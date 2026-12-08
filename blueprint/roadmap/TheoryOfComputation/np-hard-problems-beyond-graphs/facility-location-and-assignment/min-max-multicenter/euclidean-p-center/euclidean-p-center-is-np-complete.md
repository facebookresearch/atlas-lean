# EUCLIDEAN p-CENTER is NP-complete

The decision problem [EUCLIDEAN p-CENTER](euclidean-pcenter-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EUCLIDEAN p-CENTER belongs to NP](euclidean-pcenter-mem-np.md), and [SAT reduces to EUCLIDEAN p-CENTER](sat-dec-poly-many-one-red-euclidean-pcen.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Euclidean PCenter Dec](euclidean-pcenter-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EUCLIDEAN p-CENTER belongs to NP](euclidean-pcenter-mem-np.md)
- [SAT reduces to EUCLIDEAN p-CENTER](sat-dec-poly-many-one-red-euclidean-pcen.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Megiddo and K. J. Supowit, "On the complexity of some common geometric location problems", SIAM Journal on Computing 13 (1984), 182-196, doi:10.1137/0213014.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM GEOMETRIC DISK COVER.
