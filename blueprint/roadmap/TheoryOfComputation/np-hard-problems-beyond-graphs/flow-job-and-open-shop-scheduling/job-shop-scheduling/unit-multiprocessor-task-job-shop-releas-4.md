# TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i` belongs to NP](unit-multiprocessor-task-job-shop-releas-4-2.md), and [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i`](sat-dec-poly-many-one-red-unit-multiproc-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME MULTIPROCESSOR TASK JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME as a decision problem](unit-multiprocessor-task-job-shop-releas-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i` belongs to NP](unit-multiprocessor-task-job-shop-releas-4-2.md)
- [SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i`](sat-dec-poly-many-one-red-unit-multiproc-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8 (the dedicated case `J2|r_j, p_ij = 1|∑ w_j C_j`, recorded by Brucker and Knust as strongly NP-hard).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `mpt_shop` (shop problems with multiprocessor tasks), Universität Osnabrück, which lists `JMPT2|r_i; p_ij = 1|∑ w_i C_i` as minimal NP-hard in the strong sense, citing Timkovsky (1998).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 11 (the multiprocessor-task model).
