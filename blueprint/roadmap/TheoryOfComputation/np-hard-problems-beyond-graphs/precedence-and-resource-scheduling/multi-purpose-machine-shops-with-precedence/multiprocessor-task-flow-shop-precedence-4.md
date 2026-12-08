# MULTIPROCESSOR TASK FLOW SHOP WITH PRECEDENCE, MAKESPAN is NP-complete

The decision problem MULTIPROCESSOR TASK FLOW SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`FMPT|prec; p_ij = 1|C_max` belongs to NP](multiprocessor-task-flow-shop-precedence-4-2.md), and [SAT reduces to `FMPT|prec; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR TASK FLOW SHOP WITH PRECEDENCE, MAKESPAN as a decision problem](multiprocessor-task-flow-shop-precedence-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`FMPT|prec; p_ij = 1|C_max` belongs to NP](multiprocessor-task-flow-shop-precedence-4-2.md)
- [SAT reduces to `FMPT|prec; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multiprocessor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 11 (shop problems with multiprocessor tasks: the MPT flow-shop model) and Section 1.3 (precedence relations).
- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `FMPT|prec; p_ij = 1|C_max` as minimal NP-hard in the strong sense with the attribution to Timkovsky (2003).
