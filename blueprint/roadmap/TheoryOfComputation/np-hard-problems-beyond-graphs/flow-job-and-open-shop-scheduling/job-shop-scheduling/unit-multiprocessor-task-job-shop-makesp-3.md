# TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP, MAKESPAN is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max` belongs to NP](unit-multiprocessor-task-job-shop-makesp-3-2.md), and [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max`](sat-dec-poly-many-one-red-unit-multiproc-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP, MAKESPAN as a decision problem](unit-multiprocessor-task-job-shop-makesp-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max` belongs to NP](unit-multiprocessor-task-job-shop-makesp-3-2.md)
- [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max`](sat-dec-poly-many-one-red-unit-multiproc-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 11 (the multiprocessor-task model) and Section 11.2, "Job Shop Problems" (records that `JMPT2|p_ij = 1|C_max` is NP-hard, credited to Brucker and Krämer).
- P. Brucker and A. Krämer, "Shop scheduling problems with multiprocessor tasks on dedicated processors", Annals of Operations Research 57 (1995), 13-27, doi:10.1007/BF02099688 (not available; Brucker's book records the result and its attribution).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `mpt_shop` (shop problems with multiprocessor tasks), Universität Osnabrück, which lists `JMPT2|p_ij = 1|C_max` as minimal NP-hard in the strong sense, citing Brucker and Krämer (1995).
