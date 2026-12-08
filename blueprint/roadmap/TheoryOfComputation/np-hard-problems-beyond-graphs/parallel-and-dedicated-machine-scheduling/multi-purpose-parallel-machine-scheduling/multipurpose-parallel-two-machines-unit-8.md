# TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES is NP-complete

The decision problem TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM2|chains; pᵢ = 1|C_max` belongs to NP](multipurpose-parallel-two-machines-unit-8-2.md), and [SAT reduces to `PMPM2|chains; pᵢ = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-p-8.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTIPURPOSE-MACHINE SCHEDULING WITH CHAINS AND UNIT TIMES as a decision problem](multipurpose-parallel-two-machines-unit-7.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM2|chains; pᵢ = 1|C_max` belongs to NP](multipurpose-parallel-two-machines-unit-8-2.md)
- [SAT reduces to `PMPM2|chains; pᵢ = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-p-8.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.7.
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines), Section 10.1 (`PMPM2|pᵢ = 1; chains|C_max`).
