# THREE-MACHINE MULTIPROCESSOR TASK OPEN SHOP, MAKESPAN is NP-complete

The decision problem THREE-MACHINE MULTIPROCESSOR TASK OPEN SHOP, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT3||C_max` belongs to NP](multiprocessor-task-open-shop-three-mach-3-2.md), and [SAT reduces to `OMPT3||C_max`](sat-dec-poly-many-one-red-multiprocessor-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE MULTIPROCESSOR TASK OPEN SHOP, MAKESPAN as a decision problem](multiprocessor-task-open-shop-three-mach-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT3||C_max` belongs to NP](multiprocessor-task-open-shop-three-mach-3-2.md)
- [SAT reduces to `OMPT3||C_max`](sat-dec-poly-many-one-red-multiprocessor-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (multiprocessor tasks: the MPT open-shop model).
- T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23(4) (1976), 665-679, doi:10.1145/321978.321985.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `OMPT3||C_max` as minimal NP-hard (in the ordinary sense) with the attribution to Gonzalez and Sahni (1976).
