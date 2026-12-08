# SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES is NP-complete

The decision problem SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP](part-03/tardy-tasks-with-release-times-mem-np.md), and [SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-tardy-tasks-wi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES as a decision problem](tardy-tasks-with-release-times-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES belongs to NP](part-03/tardy-tasks-with-release-times-mem-np.md)
- [SAT reduces to SEQUENCING TO MINIMIZE TARDY TASKS WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-tardy-tasks-wi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS2] SEQUENCING TO MINIMIZE TARDY TASKS, p. 236, comment (with `<` empty, NP-complete "for arbitrary release times (see previous problem)", i.e. [SS1] SEQUENCING WITH RELEASE TIMES AND DEADLINES, NP-complete in the strong sense).
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 4(f) (KNAPSACK reduces to `n|1|rⱼ ≥ 0, wⱼ = 1|∑ wⱼUⱼ`).
