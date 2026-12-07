# COVERING POINTS BY LINES is NP-complete

The COVERING POINTS BY LINES decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COVERING POINTS BY LINES belongs to NP](covering-points-by-lines-mem-np.md), and [SAT reduces to COVERING POINTS BY LINES](sat-dec-poly-many-one-red-covering-point.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COVERING POINTS BY LINES as a decision problem](covering-points-by-lines-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COVERING POINTS BY LINES belongs to NP](covering-points-by-lines-mem-np.md)
- [SAT reduces to COVERING POINTS BY LINES](sat-dec-poly-many-one-red-covering-point.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Megiddo and A. Tamir, "On the complexity of locating linear facilities in the plane", Operations Research Letters 1 (1982), 194-197, doi:10.1016/0167-6377(82)90039-6.
- P. K. Agarwal, C. M. Procopiuc and K. R. Varadarajan, "Approximation algorithms for k-line center", Algorithms - ESA 2002, LNCS 2461 (2002), 54-63, doi:10.1007/3-540-45749-6_9.
