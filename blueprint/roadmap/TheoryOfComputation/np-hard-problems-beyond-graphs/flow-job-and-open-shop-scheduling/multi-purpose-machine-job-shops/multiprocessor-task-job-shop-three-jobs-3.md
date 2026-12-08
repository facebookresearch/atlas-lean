# MULTIPROCESSOR TASK JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME is NP-complete

The decision problem MULTIPROCESSOR TASK JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i belongs to NP](multiprocessor-task-job-shop-three-jobs-3-2.md), and [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i](sat-dec-poly-many-one-red-multiprocessor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR TASK JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME as a decision problem](multiprocessor-task-job-shop-three-jobs-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i belongs to NP](multiprocessor-task-job-shop-three-jobs-3-2.md)
- [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|ΣC_i](sat-dec-poly-many-one-red-multiprocessor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 11 (shop problems with multiprocessor tasks: the MPT job-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", entry `JMPT3|n=3|ΣC_i` (minimal NP-hard in the ordinary sense, citing Sotskov and Shakhlevich 1995).
- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N (`J3|n=3|ΣC_i` is NP-hard).
