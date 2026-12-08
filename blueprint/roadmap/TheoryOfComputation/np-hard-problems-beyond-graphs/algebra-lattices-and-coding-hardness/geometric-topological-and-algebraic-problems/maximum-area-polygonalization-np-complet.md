# MAXIMUM AREA POLYGONALIZATION is NP-complete

The decision problem MAXIMUM AREA POLYGONALIZATION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM AREA POLYGONALIZATION belongs to NP](maximum-area-polygonalization-mem-np.md), and [SAT reduces to MAXIMUM AREA POLYGONALIZATION](sat-dec-poly-many-one-red-maximum-area-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Maximum Area Polygonalization Dec](maximum-area-polygonalization-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM AREA POLYGONALIZATION belongs to NP](maximum-area-polygonalization-mem-np.md)
- [SAT reduces to MAXIMUM AREA POLYGONALIZATION](sat-dec-poly-many-one-red-maximum-area-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. P. Fekete, "On simple polygonalizations with optimal area", Discrete & Computational Geometry 23 (2000), 73-110, doi:10.1007/PL00009492, Theorem 4.1.
