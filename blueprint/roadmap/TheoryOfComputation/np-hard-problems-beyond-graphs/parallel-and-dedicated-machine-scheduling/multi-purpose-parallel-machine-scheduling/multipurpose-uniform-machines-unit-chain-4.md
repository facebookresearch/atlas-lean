# MULTI-PURPOSE UNIFORM MACHINES WITH CHAINS AND UNIT TIMES, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE UNIFORM MACHINES WITH CHAINS AND UNIT TIMES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`QMPM|chains;p_i=1|C_max` belongs to NP](multipurpose-uniform-machines-unit-chain-4-2.md), and [SAT reduces to `QMPM|chains;p_i=1|C_max`](sat-dec-poly-many-one-red-multipurpose-u.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE UNIFORM MACHINES WITH CHAINS AND UNIT TIMES, MAKESPAN as a decision problem](multipurpose-uniform-machines-unit-chain-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`QMPM|chains;p_i=1|C_max` belongs to NP](multipurpose-uniform-machines-unit-chain-4-2.md)
- [SAT reduces to `QMPM|chains;p_i=1|C_max`](sat-dec-poly-many-one-red-multipurpose-u.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multipurpose machine problems" (`QMPM|chains;p_i=1|C_max`, minimal NP-hard in the strong sense, citing W. Kubiak, "Exact and approximate algorithms for scheduling unit time tasks with tree-like precedence constraints", Abstracts EURO IX - TIMS XXVIII, Paris (1988), 195; that abstract was not available to us).
- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.7 (`P2|chain, fix_j, p_j = 1|C_max`, the case of two machines of speed `1` and one-machine sets).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
