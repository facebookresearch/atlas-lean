# MULTIPROCESSOR TASK OPEN SHOP WITH THREE JOBS is NP-complete

The decision problem MULTIPROCESSOR TASK OPEN SHOP WITH THREE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax belongs to NP](multiprocessor-task-open-shop-three-jobs-3-2.md), and [SAT reduces to MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax](sat-dec-poly-many-one-red-multiprocessor-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPROCESSOR TASK OPEN SHOP WITH THREE JOBS as a decision problem](multiprocessor-task-open-shop-three-jobs-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax belongs to NP](multiprocessor-task-open-shop-three-jobs-3-2.md)
- [SAT reduces to MULTIPROCESSOR-TASK OPEN SHOP OMPT|n=3|Cmax](sat-dec-poly-many-one-red-multiprocessor-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING, comment: remains NP-complete if `m = 3`; T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23 (1976), 665-679, doi:10.1145/321978.321985; P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 11 (shop problems with multiprocessor tasks); P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", entry `OMPT|n=3|C_max` (minimal NP-hard in the ordinary sense, citing Gonzalez and Sahni 1976).
