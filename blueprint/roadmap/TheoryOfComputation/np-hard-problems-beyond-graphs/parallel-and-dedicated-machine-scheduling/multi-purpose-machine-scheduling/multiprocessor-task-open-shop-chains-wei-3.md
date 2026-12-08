# TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPT2|chains; p_ij = 1|Σw_iC_i` belongs to NP](multiprocessor-task-open-shop-chains-wei-3-2.md), and [SAT reduces to `OMPT2|chains; p_ij = 1|Σw_iC_i`](sat-dec-poly-many-one-red-multiprocessor-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTIPROCESSOR TASK OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME as a decision problem](multiprocessor-task-open-shop-chains-wei-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPT2|chains; p_ij = 1|Σw_iC_i` belongs to NP](multiprocessor-task-open-shop-chains-wei-3-2.md)
- [SAT reduces to `OMPT2|chains; p_ij = 1|Σw_iC_i`](sat-dec-poly-many-one-red-multiprocessor-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `OMPT2|chains; p_ij = 1|Σw_iC_i` as minimal NP-hard in the strong sense with the attribution to Timkovsky (2003).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 11 (the MPT open-shop model).
