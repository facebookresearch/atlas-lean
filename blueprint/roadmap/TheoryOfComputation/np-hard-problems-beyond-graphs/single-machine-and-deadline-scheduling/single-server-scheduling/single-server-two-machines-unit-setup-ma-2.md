# TWO MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, MAKESPAN is NP-complete

The decision problem TWO MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan (`P2;S1|s_i=1|Cmax`) belongs to NP](single-server-two-machines-unit-setup-ma-2-2.md), and [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan (`P2;S1|s_i=1|Cmax`)](sat-dec-poly-many-one-red-single-server-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, MAKESPAN as a decision problem](single-server-two-machines-unit-setup-ma.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan (`P2;S1|s_i=1|Cmax`) belongs to NP](single-server-two-machines-unit-setup-ma-2-2.md)
- [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan (`P2;S1|s_i=1|Cmax`)](sat-dec-poly-many-one-red-single-server-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. A. Kravchenko and F. Werner, "Parallel machine scheduling problems with a single server", Mathematical and Computer Modelling 26 (1997), 1-11, doi:10.1016/S0895-7177(97)00236-7.
- N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P2;S1|s_i=1|C_max`, NP-hard and maximal pseudo-polynomially solvable, citing Hall et al. 2000 and Kravchenko and Werner 1997).
