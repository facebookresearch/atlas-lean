# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES is NP-complete

The decision problem SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP](part-03/total-completion-time-with-release-times-3-2.md), and [SAT reduces to SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-total-completi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES as a decision problem](total-completion-time-with-release-times-2-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP](part-03/total-completion-time-with-release-times-3-2.md)
- [SAT reduces to SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-total-completi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME (comment: with individual task release times instead of the partial order, NP-complete in the strong sense even if all task weights are 1).
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (KNAPSACK reduces to `1|rⱼ|∑ Cⱼ`).
