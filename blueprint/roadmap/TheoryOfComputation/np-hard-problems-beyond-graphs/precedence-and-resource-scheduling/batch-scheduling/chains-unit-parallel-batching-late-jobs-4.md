# UNIT-TIME PARALLEL BATCHING WITH CHAINS, LATE JOBS is NP-complete

The decision problem UNIT-TIME PARALLEL BATCHING WITH CHAINS, LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP](chains-unit-parallel-batching-late-jobs-4-2.md), and [SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i`](sat-dec-poly-many-one-red-chains-unit-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME PARALLEL BATCHING WITH CHAINS, LATE JOBS as a decision problem](chains-unit-parallel-batching-late-jobs-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP](chains-unit-parallel-batching-late-jobs-4-2.md)
- [SAT reduces to PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i`](sat-dec-poly-many-one-red-chains-unit-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts, T. Tautenhahn and S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1 (1998), 31-54, doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (the parallel batching model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel batching problems" (`1|chains;p_i=1;p-batch;b<n|ΣU_i`, minimal NP-hard in the strong sense, by reduction from the single machine problem `1|chains;p_i=1|ΣU_i`).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, p_j = 1|ΣU_j`; Garey and Johnson, [SS2], comment).
