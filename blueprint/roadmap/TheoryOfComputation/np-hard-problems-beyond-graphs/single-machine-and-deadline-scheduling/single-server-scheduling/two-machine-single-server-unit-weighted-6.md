# TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, WEIGHTED TARDINESS is NP-complete

The decision problem TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, WEIGHTED TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness (`P2;S1|p_i=1|Σw_iT_i`) belongs to NP](two-machine-single-server-unit-weighted-6-2.md), and [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness (`P2;S1|p_i=1|Σw_iT_i`)](sat-dec-poly-many-one-red-two-machine-si-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MACHINES WITH A SINGLE SERVER AND UNIT PROCESSING TIMES, WEIGHTED TARDINESS as a decision problem](two-machine-single-server-unit-weighted-5.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness (`P2;S1|p_i=1|Σw_iT_i`) belongs to NP](two-machine-single-server-unit-weighted-6-2.md)
- [SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total weighted tardiness (`P2;S1|p_i=1|Σw_iT_i`)](sat-dec-poly-many-one-red-two-machine-si-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
- P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results for parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457, doi:10.1002/jos.120 (the model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Parallel machine problems with a single server" (`P2;S1|p_i=1|Σw_iT_i`, minimal NP-hard in the strong sense: "Single-machine problem, Hall et al. (2000)").
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS (the single-machine problem).
