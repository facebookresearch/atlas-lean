# TWO MACHINES WITH A SINGLE SERVER AND EQUAL SETUP TIMES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO MACHINES WITH A SINGLE SERVER AND EQUAL SETUP TIMES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion time (`P2;S1|s_i=s|ΣC_i`) belongs to NP](single-server-two-machines-equal-setup-t-3-2.md), and [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion time (`P2;S1|s_i=s|ΣC_i`)](sat-dec-poly-many-one-red-single-server-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MACHINES WITH A SINGLE SERVER AND EQUAL SETUP TIMES, TOTAL COMPLETION TIME as a decision problem](single-server-two-machines-equal-setup-t-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion time (`P2;S1|s_i=s|ΣC_i`) belongs to NP](single-server-two-machines-equal-setup-t-3-2.md)
- [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, total completion time (`P2;S1|s_i=s|ΣC_i`)](sat-dec-poly-many-one-red-single-server-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P2;S1|s_i=s|ΣC_i`, minimal NP-hard in the strong sense, citing Hall et al. 2000).
