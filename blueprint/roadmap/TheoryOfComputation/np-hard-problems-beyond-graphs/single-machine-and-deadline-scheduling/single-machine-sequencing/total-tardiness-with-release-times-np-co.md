# SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES is NP-complete

The decision problem SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP](part-03/total-tardiness-with-release-times-mem-n.md), and [SAT reduces to SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-total-tardines.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES as a decision problem](total-tardiness-with-release-times-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES belongs to NP](part-03/total-tardiness-with-release-times-mem-n.md)
- [SAT reduces to SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES](part-03/sat-dec-poly-many-one-red-total-tardines.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS, p. 237, comment ("If release times are added instead, the problem is NP-complete in the strong sense for equal task weights (see SEQUENCING WITH RELEASE TIMES AND DEADLINES)").
- J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X, Theorems 4(a) and 1(j) (`n|1|rⱼ ≥ 0, wⱼ = 1|∑ wⱼCⱼ` reduces to `n|1|rⱼ ≥ 0, wⱼ = 1|∑ wⱼTⱼ`).
