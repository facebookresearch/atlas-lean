# MULTIPROCESSOR TASK FLOW SHOP WITH THREE JOBS, MAKESPAN is NP-complete

The decision problem MULTIPROCESSOR TASK FLOW SHOP WITH THREE JOBS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`) belongs to NP](multiprocessor-task-flow-shop-three-jobs-3-2.md), and [SAT reduces to MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`)](sat-dec-poly-many-one-red-multiprocessor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR TASK FLOW SHOP WITH THREE JOBS, MAKESPAN as a decision problem](multiprocessor-task-flow-shop-three-jobs-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`) belongs to NP](multiprocessor-task-flow-shop-three-jobs-3-2.md)
- [SAT reduces to MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`)](sat-dec-poly-many-one-red-multiprocessor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Krämer, *Scheduling Multiprocessor Tasks on Dedicated Processors*, PhD thesis, Universität Osnabrück, Fachbereich Mathematik/Informatik (1995).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 11 (the MPT flow-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `FMPT|n = 3|C_max` as minimal NP-hard (in the ordinary sense), citing Krämer (1995).
