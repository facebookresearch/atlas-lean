# TWO-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP](multi-purpose-unit-job-shop-release-weig-4-2.md), and [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i`](sat-dec-poly-many-one-red-multi-purpose-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME as a decision problem](multi-purpose-unit-job-shop-release-weig-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP](multi-purpose-unit-job-shop-release-weig-4-2.md)
- [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i`](sat-dec-poly-many-one-red-multi-purpose-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- recorded in P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (shop problems with multipurpose machines: `JMPM2|r_i;p_ij=1|Σw_iC_i`, minimal NP-hard in the strong sense, Timkovsky (1998)).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (the MPM job shop model).
