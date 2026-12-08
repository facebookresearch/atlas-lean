# SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT WEIGHTS, TOTAL COMPLETION TIME is NP-complete

The decision problem SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT WEIGHTS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights belongs to NP](precedence-unit-weight-completion-mem-np.md), and [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights](sat-dec-poly-many-one-red-precedence-uni.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SINGLE-MACHINE PRECEDENCE SCHEDULING WITH UNIT WEIGHTS, TOTAL COMPLETION TIME as a decision problem](precedence-unit-weight-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights belongs to NP](precedence-unit-weight-completion-mem-np.md)
- [SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights](sat-dec-poly-many-one-red-precedence-uni.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME (comment: NP-complete in the strong sense and remains so even if all task weights are 1).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints", Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22.
- E. L. Lawler, "Sequencing jobs to minimize total weighted completion time subject to precedence constraints", Annals of Discrete Mathematics 2 (1978), 75-90, doi:10.1016/S0167-5060(08)70323-6.
