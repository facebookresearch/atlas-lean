# EUCLIDEAN LINE COVER (covering lines by points) is NP-complete

The decision problem EUCLIDEAN LINE COVER (covering lines by points) belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EUCLIDEAN LINE COVER belongs to NP](euclidean-line-cover-mem-np.md), and [SAT reduces to EUCLIDEAN LINE COVER](sat-dec-poly-many-one-red-euclidean-line.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EUCLIDEAN LINE COVER (covering lines by points) as a decision problem](euclidean-line-cover-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EUCLIDEAN LINE COVER belongs to NP](euclidean-line-cover-mem-np.md)
- [SAT reduces to EUCLIDEAN LINE COVER](sat-dec-poly-many-one-red-euclidean-line.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982), 381-395, doi:10.1016/0196-6774(82)90032-3 (comment on problem [2], the dual EUCLIDEAN LINE COVER).
- N. Megiddo and A. Tamir, "On the complexity of locating linear facilities in the plane", Operations Research Letters 1 (1982), 194-197, doi:10.1016/0167-6377(82)90039-6.
