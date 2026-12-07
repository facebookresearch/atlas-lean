# EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE is NP-complete

The decision problem EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE belongs to NP](earliness-tardiness-restrictive-common-d-4-2.md), and [SAT reduces to EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE](sat-dec-poly-many-one-red-earliness-tard.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE as a decision problem](earliness-tardiness-restrictive-common-d-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE belongs to NP](earliness-tardiness-restrictive-common-d-4-2.md)
- [SAT reduces to EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE](sat-dec-poly-many-one-red-earliness-tard.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. G. Hall, W. Kubiak, and S. P. Sethi, "Earliness-tardiness scheduling problems, II: deviation of completion times about a restrictive common due date", Operations Research 39 (1991), 847-856, doi:10.1287/opre.39.5.847 (the recognition version is NP-complete in the ordinary sense).
- J. A. Hoogeveen and S. L. van de Velde, "Scheduling around a small common due date", European Journal of Operational Research 55 (1991), 237-242, doi:10.1016/0377-2217(91)90228-N (Theorem 3, with all weights equal to 1; independent proof).
