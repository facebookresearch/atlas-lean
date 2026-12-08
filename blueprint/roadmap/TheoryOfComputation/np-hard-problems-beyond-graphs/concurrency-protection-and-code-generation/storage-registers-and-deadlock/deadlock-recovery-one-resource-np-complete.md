# DEADLOCK RECOVERY with a single resource type is NP-complete

The decision problem DEADLOCK RECOVERY with a single resource type belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEADLOCK RECOVERY with a single resource type belongs to NP](deadlock-recovery-one-resource-mem-np.md), and [SAT reduces to DEADLOCK RECOVERY with a single resource type](sat-dec-poly-many-one-red-deadlock-recov.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEADLOCK RECOVERY with a single resource type as a decision problem](deadlock-recovery-one-resource-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEADLOCK RECOVERY with a single resource type belongs to NP](deadlock-recovery-one-resource-mem-np.md)
- [SAT reduces to DEADLOCK RECOVERY with a single resource type](sat-dec-poly-many-one-red-deadlock-recov.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 4(3) (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem [3] DEADLOCK RECOVERY, comment ("NP-complete but solvable in time pseudo-polynomial in K if m = 1", credited there to J. Y.-T. Leung, "Complexity of optimal deadlock recovery", manuscript (1983)), with the question as corrected in the column of Journal of Algorithms 5(1) (1984), 147-160, doi:10.1016/0196-6774(84)90045-2 (which says the results of that manuscript and of Leung and Lai concern the sequential version).
- J. Y.-T. Leung and E. K. Lai, "On minimum cost recovery from system deadlock", IEEE Transactions on Computers C-28(9) (1979), 671-677, doi:10.1109/TC.1979.1675435.
