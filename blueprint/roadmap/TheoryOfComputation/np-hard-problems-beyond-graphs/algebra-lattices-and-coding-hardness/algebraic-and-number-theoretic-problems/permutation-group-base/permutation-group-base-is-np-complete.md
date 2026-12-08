# PERMUTATION GROUP BASE is NP-complete

The decision problem [PERMUTATION GROUP BASE](permutation-group-base-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERMUTATION GROUP BASE belongs to NP](permutation-group-base-mem-np.md), and [SAT reduces to PERMUTATION GROUP BASE](sat-dec-poly-many-one-red-permutation-gr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Permutation Group Base Dec](permutation-group-base-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERMUTATION GROUP BASE belongs to NP](permutation-group-base-mem-np.md)
- [SAT reduces to PERMUTATION GROUP BASE](sat-dec-poly-many-one-red-permutation-gr.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. D. Blaha, "Minimum bases for permutation groups: the greedy approximation", Journal of Algorithms 13 (1992), 297-306, doi:10.1016/0196-6774(92)90020-D.
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM PERMUTATION GROUP BASE (section Miscellaneous).
