# JOB SHOP WITH A FIXED NUMBER OF JOBS, WEIGHTED NUMBER OF LATE JOBS is NP-complete

For every natural number $k \ge 3$, the decision problem JOB SHOP WITH A FIXED NUMBER OF JOBS, WEIGHTED NUMBER OF LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` belongs to NP for every fixed `k ≥ 3`](job-shop-fixed-jobs-weighted-late-jobs-m.md), and [SAT reduces to JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-job-shop-fixed.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [JOB SHOP WITH A FIXED NUMBER OF JOBS, WEIGHTED NUMBER OF LATE JOBS as a decision problem](job-shop-fixed-jobs-weighted-late-jobs-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` belongs to NP for every fixed `k ≥ 3`](job-shop-fixed-jobs-weighted-late-jobs-m.md)
- [SAT reduces to JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-job-shop-fixed.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N (`J3|n=3|C_max` is NP-hard).
- M. Middendorf and V. G. Timkovsky, "Transversal graphs for partially ordered sets: sequencing, merging and scheduling problems", Journal of Combinatorial Optimization 3 (1999), 417-435, doi:10.1023/A:1009827520712 (pseudo-polynomial algorithm for each fixed `k`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop` (job shop problems without preemption): `J|prec;r_i;n=k|Σw_iU_i` maximal pseudo-polynomially solvable (Middendorf and Timkovsky 1999), `J3|n=3|C_max` minimal NP-hard (Sotskov and Shakhlevich 1995).
