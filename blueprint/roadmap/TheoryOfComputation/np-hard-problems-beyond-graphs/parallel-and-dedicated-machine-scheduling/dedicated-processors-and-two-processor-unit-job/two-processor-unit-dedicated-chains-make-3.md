# TWO DEDICATED PROCESSORS WITH UNIT TIMES AND CHAINS, MAKESPAN is NP-complete

The decision problem TWO DEDICATED PROCESSORS WITH UNIT TIMES AND CHAINS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` belongs to NP](two-processor-unit-dedicated-chains-make-3-2.md), and [SAT reduces to DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max`](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO DEDICATED PROCESSORS WITH UNIT TIMES AND CHAINS, MAKESPAN as a decision problem](two-processor-unit-dedicated-chains-make-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` belongs to NP](two-processor-unit-dedicated-chains-make-3-2.md)
- [SAT reduces to DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max`](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.7.
- J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24, doi:10.1016/0166-218X(83)90012-4 (the approach of the proof).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Multiprocessor task problems with dedicated processors" (`P2|chains;p_i=1;fix_i|C_max`, minimal NP-hard in the strong sense).
