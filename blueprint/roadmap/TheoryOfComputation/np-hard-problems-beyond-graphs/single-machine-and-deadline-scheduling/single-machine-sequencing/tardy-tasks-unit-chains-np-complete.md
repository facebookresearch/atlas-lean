# SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TARDY TASKS is NP-complete

The decision problem SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TARDY TASKS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP for unit lengths and chains](part-02/tardy-tasks-unit-chains-mem-np.md), and [SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS for unit lengths and chains](part-02/sat-dec-poly-many-one-red-tardy-tasks-un.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING UNIT TASKS WITH CHAIN PRECEDENCE TO MINIMIZE TARDY TASKS as a decision problem](tardy-tasks-unit-chains-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP for unit lengths and chains](part-02/tardy-tasks-unit-chains-mem-np.md)
- [SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS for unit lengths and chains](part-02/sat-dec-poly-many-one-red-tardy-tasks-un.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS2] SEQUENCING TO MINIMIZE TARDY TASKS (comment: remains NP-complete even if all task lengths are 1 and `<` consists only of "chains", credited to Lenstra 1977).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, pⱼ = 1|∑ Uⱼ`).
