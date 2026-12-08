# UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN is NP-complete

The decision problem UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP](unit-open-shop-precedence-makespan-mem-n.md), and [SAT reduces to OPEN SHOP O|p_ij=1;prec|Cmax](sat-dec-poly-many-one-red-unit-open-shop-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN as a decision problem](unit-open-shop-precedence-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP](unit-open-shop-precedence-makespan-mem-n.md)
- [SAT reduces to OPEN SHOP O|p_ij=1;prec|Cmax](sat-dec-poly-many-one-red-unit-open-shop-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables (class "Open-shop problems without preemption", minimal NP-hard entry `O | p_ij = 1; prec | C_max`, NP-hard in the strong sense, credited to Timkovsky (2003)).
- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
