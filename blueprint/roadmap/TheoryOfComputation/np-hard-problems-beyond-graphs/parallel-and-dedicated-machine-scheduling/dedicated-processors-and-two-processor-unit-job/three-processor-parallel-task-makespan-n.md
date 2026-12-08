# THREE-PROCESSOR SCHEDULING OF PARALLEL TASKS, MAKESPAN is NP-complete

The decision problem THREE-PROCESSOR SCHEDULING OF PARALLEL TASKS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax` belongs to NP](three-processor-parallel-task-makespan-m.md), and [SAT reduces to THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax`](sat-dec-poly-many-one-red-three-processo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR SCHEDULING OF PARALLEL TASKS, MAKESPAN as a decision problem](three-processor-parallel-task-makespan-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax` belongs to NP](three-processor-parallel-task-makespan-m.md)
- [SAT reduces to THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax`](sat-dec-poly-many-one-red-three-processo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (the case in which every task has size `1`).
- J. Du and J. Y.-T. Leung, "Complexity of scheduling parallel task systems", SIAM Journal on Discrete Mathematics 2 (1989), 473-487, doi:10.1137/0402042 (pseudo-polynomial algorithm for three processors).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Section 11.4 (tasks of type `sizeᵢ`).
