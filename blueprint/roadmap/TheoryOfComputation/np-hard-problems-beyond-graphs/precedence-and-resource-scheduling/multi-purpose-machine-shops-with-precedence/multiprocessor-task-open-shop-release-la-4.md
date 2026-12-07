# MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, LATE JOBS is NP-complete

The decision problem MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT|r_i; p_ij = 1|∑ U_i` belongs to NP](multiprocessor-task-open-shop-release-la-4-2.md), and [SAT reduces to `OMPT|r_i; p_ij = 1|∑ U_i`](sat-dec-poly-many-one-red-multiprocessor-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, LATE JOBS as a decision problem](multiprocessor-task-open-shop-release-la-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT|r_i; p_ij = 1|∑ U_i` belongs to NP](multiprocessor-task-open-shop-release-la-4-2.md)
- [SAT reduces to `OMPT|r_i; p_ij = 1|∑ U_i`](sat-dec-poly-many-one-red-multiprocessor-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. A. Kravchenko, "On the complexity of minimizing the number of late jobs in unit time open shop", Discrete Applied Mathematics 100 (2000), 127-132, doi:10.1016/S0166-218X(99)00202-4.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `OMPT|r_i; p_ij = 1|∑ U_i` as minimal NP-hard in the strong sense with the attribution to Kravchenko (1999).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 11 (the MPT open-shop model).
