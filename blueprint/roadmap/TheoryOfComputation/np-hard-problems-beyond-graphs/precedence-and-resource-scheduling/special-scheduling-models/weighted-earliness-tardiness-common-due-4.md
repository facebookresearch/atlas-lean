# WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE is NP-complete

The decision problem WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP](weighted-earliness-tardiness-common-due-4-2.md), and [SAT reduces to WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE](sat-dec-poly-many-one-red-weighted-earli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE as a decision problem](weighted-earliness-tardiness-common-due-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP](weighted-earliness-tardiness-common-due-4-2.md)
- [SAT reduces to WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE](sat-dec-poly-many-one-red-weighted-earli.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. G. Hall and M. E. Posner, "Earliness-tardiness scheduling problems, I: weighted deviation of completion times about a common due date", Operations Research 39 (1991), 836-846, doi:10.1287/opre.39.5.836.
