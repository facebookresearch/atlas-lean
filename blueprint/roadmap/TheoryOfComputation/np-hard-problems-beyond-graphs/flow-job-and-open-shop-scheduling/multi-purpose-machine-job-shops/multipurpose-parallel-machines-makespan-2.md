# MULTI-PURPOSE PARALLEL MACHINES, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE PARALLEL MACHINES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM||C_max` belongs to NP](multipurpose-parallel-machines-makespan-2-2.md), and [SAT reduces to `PMPM||C_max`](sat-dec-poly-many-one-red-multipurpose-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE PARALLEL MACHINES, MAKESPAN as a decision problem](multipurpose-parallel-machines-makespan.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM||C_max` belongs to NP](multipurpose-parallel-machines-makespan-2-2.md)
- [SAT reduces to `PMPM||C_max`](sat-dec-poly-many-one-red-multipurpose-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (comment: "NP-complete in the strong sense for `m` arbitrary (3-PARTITION is a special case)").
- M. R. Garey and D. S. Johnson, ""Strong" NP-completeness results: motivation, examples, and implications", Journal of the ACM 25 (1978), 499-508, doi:10.1145/322077.322090.
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Multipurpose machine problems" (`PMPM||C_max`, minimal NP-hard in the strong sense, credited to Garey and Johnson (1978)).
