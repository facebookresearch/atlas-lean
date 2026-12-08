# PARALLEL MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, TOTAL COMPLETION TIME is NP-complete

The decision problem PARALLEL MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time (`P;S1|s_i=1|ΣC_i`) belongs to NP](single-server-unit-setup-total-completio-4-2.md), and [SAT reduces to PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time (`P;S1|s_i=1|ΣC_i`)](sat-dec-poly-many-one-red-single-server-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARALLEL MACHINES WITH A SINGLE SERVER AND UNIT SETUP TIMES, TOTAL COMPLETION TIME as a decision problem](single-server-unit-setup-total-completio-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time (`P;S1|s_i=1|ΣC_i`) belongs to NP](single-server-unit-setup-total-completio-4-2.md)
- [SAT reduces to PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time (`P;S1|s_i=1|ΣC_i`)](sat-dec-poly-many-one-red-single-server-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results for parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457, doi:10.1002/jos.120.
- N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1 (the model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P;S1|s_i=1|ΣC_i`, minimal NP-hard in the strong sense, citing Brucker et al. 2002).
