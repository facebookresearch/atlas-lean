# SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TOTAL TARDINESS is NP-complete

The decision problem SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times belongs to NP](part-01/chains-unit-task-tardiness-mem-np.md), and [SAT reduces to SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times](part-01/sat-dec-poly-many-one-red-chains-unit-ta.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TOTAL TARDINESS as a decision problem](chains-unit-task-tardiness-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times belongs to NP](part-01/chains-unit-task-tardiness-mem-np.md)
- [SAT reduces to SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times](part-01/sat-dec-poly-many-one-red-chains-unit-ta.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with precedence constraints", ORSA Journal on Computing 2 (1990), 346-352, doi:10.1287/ijoc.2.4.346 (`1|chains, pⱼ = 1|∑ Tⱼ`).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3 (the scheduling model and the chain-like precedence relation).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (single machine problems: `1|chains; pᵢ = 1|∑ Tᵢ`, minimal NP-hard in the strong sense, Leung and Young (1990)).
