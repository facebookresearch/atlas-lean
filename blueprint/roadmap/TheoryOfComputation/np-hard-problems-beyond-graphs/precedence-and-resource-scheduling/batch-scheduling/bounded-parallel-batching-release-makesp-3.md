# BOUNDED PARALLEL BATCHING WITH RELEASE DATES, MAKESPAN is NP-complete

The decision problem BOUNDED PARALLEL BATCHING WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`) belongs to NP](bounded-parallel-batching-release-makesp-3-2.md), and [SAT reduces to BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`)](sat-dec-poly-many-one-red-bounded-parall-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED PARALLEL BATCHING WITH RELEASE DATES, MAKESPAN as a decision problem](bounded-parallel-batching-release-makesp-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`) belongs to NP](bounded-parallel-batching-release-makesp-3-2.md)
- [SAT reduces to BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`)](sat-dec-poly-many-one-red-bounded-parall-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54, doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (`1|p-batch;r_j;b<n|C_max` strongly NP-hard, even for `b = 2`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `bat_p` (parallel batching), entry `1|p-batch;r_i;b<n|C_max`: minimal NP-hard in the strong sense.
