# TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, MAKESPAN is NP-complete

The decision problem TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT2|r_i|C_max` belongs to NP](multiprocessor-task-open-shop-two-machin-7-2.md), and [SAT reduces to `OMPT2|r_i|C_max`](sat-dec-poly-many-one-red-multiprocessor-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH RELEASE DATES, MAKESPAN as a decision problem](multiprocessor-task-open-shop-two-machin-6.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT2|r_i|C_max` belongs to NP](multiprocessor-task-open-shop-two-machin-7-2.md)
- [SAT reduces to `OMPT2|r_i|C_max`](sat-dec-poly-many-one-red-multiprocessor-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks" (`OMPT2|r_i|C_max`, minimal NP-hard in the strong sense, credited to Lawler, Lenstra, and Rinnooy Kan 1981, 1982).
- E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Minimizing maximum lateness in a two-machine open shop", Mathematics of Operations Research 6 (1981), 153-158, doi:10.1287/moor.6.1.153; Erratum, Mathematics of Operations Research 7 (1982), 635, doi:10.1287/moor.7.4.635 (the two-machine open shop, the case `μ_j = {M_j}`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (the MPT open-shop model).
