# MULTI-PURPOSE PARALLEL MACHINES, TWO MACHINES, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE PARALLEL MACHINES, TWO MACHINES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM2||C_max` belongs to NP](multipurpose-parallel-two-machines-makes-3-2.md), and [SAT reduces to `PMPM2||C_max`](sat-dec-poly-many-one-red-multipurpose-p-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE PARALLEL MACHINES, TWO MACHINES, MAKESPAN as a decision problem](multipurpose-parallel-two-machines-makes-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM2||C_max` belongs to NP](multipurpose-parallel-two-machines-makes-3-2.md)
- [SAT reduces to `PMPM2||C_max`](sat-dec-poly-many-one-red-multipurpose-p-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS8] MULTIPROCESSOR SCHEDULING (comment: remains NP-complete for `m = 2`).
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Multipurpose machine problems" (`PMPM2||C_max`, minimal NP-hard, credited to Lenstra et al. (1977)).
