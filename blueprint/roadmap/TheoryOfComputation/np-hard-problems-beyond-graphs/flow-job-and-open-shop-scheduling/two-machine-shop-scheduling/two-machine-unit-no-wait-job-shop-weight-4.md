# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP](two-machine-unit-no-wait-job-shop-weight-4-2.md), and [SAT reduces to TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME,](sat-dec-poly-many-one-red-two-machine-un-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME as a decision problem](two-machine-unit-no-wait-job-shop-weight-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME, belongs to NP](two-machine-unit-no-wait-job-shop-weight-4-2.md)
- [SAT reduces to TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME,](sat-dec-poly-many-one-red-two-machine-un-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class table "Job-shop problems with nowait" (`J2|p_ij=1;no-wait|∑ w_iC_i`: minimal NP-hard, in the ordinary sense, Timkovsky (1998)).
