# TWO MACHINES WITH A SINGLE SERVER AND EQUAL PROCESSING TIMES, MAKESPAN is NP-complete

The decision problem TWO MACHINES WITH A SINGLE SERVER AND EQUAL PROCESSING TIMES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan (`P2;S1|p_i=p|C_max`) belongs to NP](two-machine-single-server-equal-processi-4-2.md), and [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan (`P2;S1|p_i=p|C_max`)](sat-dec-poly-many-one-red-two-machine-si.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MACHINES WITH A SINGLE SERVER AND EQUAL PROCESSING TIMES, MAKESPAN as a decision problem](two-machine-single-server-equal-processi-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan (`P2;S1|p_i=p|C_max`) belongs to NP](two-machine-single-server-equal-processi-4-2.md)
- [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, makespan (`P2;S1|p_i=p|C_max`)](sat-dec-poly-many-one-red-two-machine-si.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results for parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457, doi:10.1002/jos.120.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P2;S1|p_i=p|C_max`, minimal NP-hard in the ordinary sense, citing Brucker et al. 2002).
