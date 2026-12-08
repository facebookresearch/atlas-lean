# DEADLOCK RECOVERY is NP-complete

The decision problem DEADLOCK RECOVERY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEADLOCK RECOVERY belongs to NP](deadlock-recovery-mem-np.md), and [SAT reduces to DEADLOCK RECOVERY](sat-dec-poly-many-one-red-deadlock-recov-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEADLOCK RECOVERY as a decision problem](deadlock-recovery-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEADLOCK RECOVERY belongs to NP](deadlock-recovery-mem-np.md)
- [SAT reduces to DEADLOCK RECOVERY](sat-dec-poly-many-one-red-deadlock-recov-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 4(3) (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem DEADLOCK RECOVERY, as corrected in the column of Journal of Algorithms 5(1) (1984), 147-160, doi:10.1016/0196-6774(84)90045-2.
- J. Y.-T. Leung and E. K. Lai, "On minimum cost recovery from system deadlock", IEEE Transactions on Computers C-28(9) (1979), 671-677, doi:10.1109/TC.1979.1675435.
