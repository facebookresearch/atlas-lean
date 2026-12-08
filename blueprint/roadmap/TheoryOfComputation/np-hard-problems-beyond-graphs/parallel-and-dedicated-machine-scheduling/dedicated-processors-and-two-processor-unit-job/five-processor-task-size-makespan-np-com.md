# FIVE-PROCESSOR SCHEDULING WITH TASK SIZES, MAKESPAN is NP-complete

The decision problem FIVE-PROCESSOR SCHEDULING WITH TASK SIZES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max` belongs to NP](five-processor-task-size-makespan-mem-np.md), and [SAT reduces to FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max`](sat-dec-poly-many-one-red-five-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FIVE-PROCESSOR SCHEDULING WITH TASK SIZES, MAKESPAN as a decision problem](five-processor-task-size-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max` belongs to NP](five-processor-task-size-makespan-mem-np.md)
- [SAT reduces to FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max`](sat-dec-poly-many-one-red-five-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Du and J. Y.-T. Leung, "Complexity of scheduling parallel task systems", SIAM Journal on Discrete Mathematics 2 (1989), 473-487, doi:10.1137/0402042 (only the abstract was available).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `pmpt_nop` (multiprocessor tasks on parallel processors, without preemption), entry `P5|size_i|C_max` (minimal NP-hard in the strong sense, citing Du and Leung 1989).
