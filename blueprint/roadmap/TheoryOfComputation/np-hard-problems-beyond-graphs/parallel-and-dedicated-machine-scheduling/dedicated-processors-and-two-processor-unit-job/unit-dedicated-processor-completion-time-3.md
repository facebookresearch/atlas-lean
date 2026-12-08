# UNIT-TIME SCHEDULING WITH DEDICATED PROCESSOR SETS, TOTAL COMPLETION TIME is NP-complete

The decision problem UNIT-TIME SCHEDULING WITH DEDICATED PROCESSOR SETS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑ Cⱼ`) belongs to NP](unit-dedicated-processor-completion-time-3-2.md), and [SAT reduces to UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑ Cⱼ`)](sat-dec-poly-many-one-red-unit-dedicated.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME SCHEDULING WITH DEDICATED PROCESSOR SETS, TOTAL COMPLETION TIME as a decision problem](unit-dedicated-processor-completion-time-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑ Cⱼ`) belongs to NP](unit-dedicated-processor-completion-time-3-2.md)
- [SAT reduces to UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑ Cⱼ`)](sat-dec-poly-many-one-red-unit-dedicated.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 3.5 (`P|fixⱼ, pⱼ = 1|∑ Cⱼ` is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Multiprocessor task problems with dedicated processors", which lists the problem as minimal NP-hard with this attribution.
