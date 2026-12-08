# TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, TOTAL TARDINESS is NP-complete

The decision problem TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM2|chains; p_i=1|ΣT_i` belongs to NP](multipurpose-parallel-two-machines-unit-12-2.md), and [SAT reduces to `PMPM2|chains; p_i=1|ΣT_i`](sat-dec-poly-many-one-red-multipurpose-p-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS AND UNIT TIMES, TOTAL TARDINESS as a decision problem](multipurpose-parallel-two-machines-unit-11.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM2|chains; p_i=1|ΣT_i` belongs to NP](multipurpose-parallel-two-machines-unit-12-2.md)
- [SAT reduces to `PMPM2|chains; p_i=1|ΣT_i`](sat-dec-poly-many-one-red-multipurpose-p-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with precedence constraints", ORSA Journal on Computing 2 (1990), 346-352, doi:10.1287/ijoc.2.4.346 (`1|chains, pⱼ = 1|∑ Tⱼ`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multi-purpose machine problems" (`PMPM2|chains; p_i=1|ΣT_i`, minimal NP-hard in the strong sense, as a single-machine problem).
