# TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, TOTAL TARDINESS is NP-complete

The decision problem TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness (`P2;S1|p_i=1|ΣT_i`) belongs to NP](two-machine-single-server-unit-total-tar-4-2.md), and [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness (`P2;S1|p_i=1|ΣT_i`)](sat-dec-poly-many-one-red-two-machine-si-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, TOTAL TARDINESS as a decision problem](two-machine-single-server-unit-total-tar-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness (`P2;S1|p_i=1|ΣT_i`) belongs to NP](two-machine-single-server-unit-total-tar-4-2.md)
- [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness (`P2;S1|p_i=1|ΣT_i`)](sat-dec-poly-many-one-red-two-machine-si-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P2;S1|p_i=1|ΣT_i`, minimal NP-hard in the ordinary sense: "Single-machine problem, Hall et al. (2000)").
- J. Du and J. Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard", Mathematics of Operations Research 15 (1990), 483-495, doi:10.1287/moor.15.3.483 (the single-machine problem).
