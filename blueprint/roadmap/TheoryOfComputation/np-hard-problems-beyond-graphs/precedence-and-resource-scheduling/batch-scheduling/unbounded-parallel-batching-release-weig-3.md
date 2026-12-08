# UNBOUNDED PARALLEL BATCHING WITH RELEASE DATES, WEIGHTED NUMBER OF LATE JOBS is NP-complete

The decision problem UNBOUNDED PARALLEL BATCHING WITH RELEASE DATES, WEIGHTED NUMBER OF LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES (`1|p-batch;r_i|Σw_iU_i`) belongs to NP](unbounded-parallel-batching-release-weig-3-2.md), and [SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES (`1|p-batch;r_i|Σw_iU_i`)](sat-dec-poly-many-one-red-unbounded-para.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNBOUNDED PARALLEL BATCHING WITH RELEASE DATES, WEIGHTED NUMBER OF LATE JOBS as a decision problem](unbounded-parallel-batching-release-weig-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES (`1|p-batch;r_i|Σw_iU_i`) belongs to NP](unbounded-parallel-batching-release-weig-3-2.md)
- [SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES (`1|p-batch;r_i|Σw_iU_i`)](sat-dec-poly-many-one-red-unbounded-para.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54, doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (`1|p-batch|Σw_jU_j` NP-hard).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `bat_p` (parallel batching), entry `1|p-batch;r_i|Σw_iU_i`.
