# TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete

The decision problem TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` belongs to NP](unit-open-shop-transportation-delays-mem.md), and [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max`](sat-dec-poly-many-one-red-unit-open-shop-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN as a decision problem](unit-open-shop-transportation-delays-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max` belongs to NP](unit-open-shop-transportation-delays-mem.md)
- [SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max`](sat-dec-poly-many-one-red-unit-open-shop-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Section 3.8, Theorem 2.
- W. Yu, H. Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with delays and unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348, doi:10.1023/B:JOSH.0000036858.59787.c2.
