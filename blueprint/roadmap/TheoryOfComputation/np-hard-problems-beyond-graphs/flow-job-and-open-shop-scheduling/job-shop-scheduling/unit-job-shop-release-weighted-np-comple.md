# TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [J2|p_ij=1;r_j|Σw_jC_j belongs to NP](unit-job-shop-release-weighted-mem-np.md), and [SAT reduces to J2|p_ij=1;r_j|Σw_jC_j](sat-dec-poly-many-one-red-unit-job-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME JOB SHOP WITH RELEASE DATES, WEIGHTED COMPLETION TIME as a decision problem](unit-job-shop-release-weighted-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [J2|p_ij=1;r_j|Σw_jC_j belongs to NP](unit-job-shop-release-weighted-mem-np.md)
- [SAT reduces to J2|p_ij=1;r_j|Σw_jC_j](sat-dec-poly-many-one-red-unit-job-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- recorded in P. Brucker and S. Knust, "Complexity results for scheduling problems", table "Job-shop problems without preemption" (minimal NP-hard in the strong sense).
