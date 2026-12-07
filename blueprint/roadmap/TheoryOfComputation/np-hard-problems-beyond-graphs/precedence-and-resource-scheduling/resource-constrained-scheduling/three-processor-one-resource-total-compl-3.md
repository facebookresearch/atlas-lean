# THREE-PROCESSOR ONE-RESOURCE SCHEDULING, TOTAL COMPLETION TIME is NP-complete

The decision problem THREE-PROCESSOR ONE-RESOURCE SCHEDULING, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP for one resource and three processors](three-processor-one-resource-total-compl-3-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME for one resource and three processors](sat-dec-poly-many-one-red-three-processo-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR ONE-RESOURCE SCHEDULING, TOTAL COMPLETION TIME as a decision problem](three-processor-one-resource-total-compl-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP for one resource and three processors](three-processor-one-resource-total-compl-3-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME for one resource and three processors](sat-dec-poly-many-one-red-three-processo-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource constraints: classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24, doi:10.1016/0166-218X(83)90012-4 (Section 4.1: the strong NP-hardness of `P3 | res1··, p_j = 1 | C_max`, their Theorem 4, carries over to `ΣC_j`).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME, pp. 240-241, comment: "If resources are allowed, the same subcases mentioned under RESOURCE CONSTRAINED SCHEDULING are NP-complete, even for equal weights [Blazewicz, 1977a]", and [SS10] RESOURCE CONSTRAINED SCHEDULING, p. 239, comment: "NP-complete in the strong sense, even if `r = 1` and `m = 3`".
