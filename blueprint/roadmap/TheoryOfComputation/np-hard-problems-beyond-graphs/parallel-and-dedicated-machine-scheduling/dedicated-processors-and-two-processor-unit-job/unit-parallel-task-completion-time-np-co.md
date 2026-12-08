# UNIT-TIME PARALLEL TASKS, TOTAL COMPLETION TIME is NP-complete

The decision problem UNIT-TIME PARALLEL TASKS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`) belongs to NP](unit-parallel-task-completion-time-mem-n.md), and [SAT reduces to UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`)](sat-dec-poly-many-one-red-unit-parallel.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME PARALLEL TASKS, TOTAL COMPLETION TIME as a decision problem](unit-parallel-task-completion-time-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`) belongs to NP](unit-parallel-task-completion-time-mem-n.md)
- [SAT reduces to UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound (`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`)](sat-dec-poly-many-one-red-unit-parallel.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Drozdowski and P. Dell'Olmo, "Scheduling multiprocessor tasks for mean flow time criterion", Computers & Operations Research 27 (2000), 571-585, doi:10.1016/S0305-0548(99)00048-9 (abstract: "When tasks have unit execution time and the number of processors is arbitrary the problem is shown to be computationally hard").
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Multiprocessor task problems with parallel processors", which lists `P|pᵢ = 1; sizeᵢ|∑ Cᵢ` as minimal NP-hard with this attribution.
