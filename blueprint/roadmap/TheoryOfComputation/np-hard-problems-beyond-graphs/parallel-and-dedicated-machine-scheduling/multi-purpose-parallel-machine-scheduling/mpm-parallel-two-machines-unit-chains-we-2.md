# TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM2|chains; p_i=1|Σw_iC_i` belongs to NP](mpm-parallel-two-machines-unit-chains-we-2-2.md), and [SAT reduces to `PMPM2|chains; p_i=1|Σw_iC_i`](sat-dec-poly-many-one-red-mpm-parallel-t.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME as a decision problem](mpm-parallel-two-machines-unit-chains-we.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM2|chains; p_i=1|Σw_iC_i` belongs to NP](mpm-parallel-two-machines-unit-chains-we-2-2.md)
- [SAT reduces to `PMPM2|chains; p_i=1|Σw_iC_i`](sat-dec-poly-many-one-red-mpm-parallel-t.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1.
- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8 (the full texts of both papers were not available).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Parallel machine problems without preemption" (`P2|p_i=1;chains|Σw_iC_i`, minimal NP-hard in the strong sense, credited to Timkovsky (2003)) and class "Multipurpose machine problems" (`PMPM2|chains;p_i=1|Σw_iC_i`, minimal NP-hard in the strong sense, credited to Timkovsky (1998)).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
