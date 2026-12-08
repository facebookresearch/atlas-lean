# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`J2|p_ij = 1; r_i; no-wait|ΣC_i` belongs to NP](two-machine-unit-no-wait-job-shop-releas-8-2.md), and [SAT reduces to `J2|p_ij = 1; r_i; no-wait|ΣC_i`](sat-dec-poly-many-one-red-two-machine-un-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME as a decision problem](two-machine-unit-no-wait-job-shop-releas-7.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`J2|p_ij = 1; r_i; no-wait|ΣC_i` belongs to NP](two-machine-unit-no-wait-job-shop-releas-8-2.md)
- [SAT reduces to `J2|p_ij = 1; r_i; no-wait|ΣC_i`](sat-dec-poly-many-one-red-two-machine-un-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85(2) (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Job-shop problems with nowait", which lists `J2|p_ij = 1; r_i; no-wait|ΣC_i` as minimal NP-hard in the strong sense with the attribution to Timkovsky (1998).
- P. Brucker, *Scheduling Algorithms*, Springer, Section 6.4 (the job-shop model).
