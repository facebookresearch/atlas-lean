# PARTITION INTO 4-CYCLES FOR PLANAR GRAPHS is NP-complete

The decision problem PARTITION INTO 4-CYCLES FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO 4-CYCLES on planar graphs belongs to NP](partition-into-four-cycles-planar-mem-np.md), and [SAT reduces to PARTITION INTO 4-CYCLES on planar graphs](sat-dec-poly-many-one-red-partition-into-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO 4-CYCLES FOR PLANAR GRAPHS as a decision problem](partition-into-four-cycles-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO 4-CYCLES on planar graphs belongs to NP](partition-into-four-cycles-planar-mem-np.md)
- [SAT reduces to PARTITION INTO 4-CYCLES on planar graphs](sat-dec-poly-many-one-red-partition-into-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- F. Berman, D. Johnson, T. Leighton, P. W. Shor and L. Snyder, "Generalized planar matching", Journal of Algorithms 11 (1990), 153-184, doi:10.1016/0196-6774(90)90001-U.
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4 (PARTITION INTO 4-CYCLES).
