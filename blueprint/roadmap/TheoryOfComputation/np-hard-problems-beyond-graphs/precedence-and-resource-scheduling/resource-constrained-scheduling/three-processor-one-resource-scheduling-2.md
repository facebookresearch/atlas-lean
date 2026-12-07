# THREE-PROCESSOR ONE-RESOURCE SCHEDULING is NP-complete

The decision problem THREE-PROCESSOR ONE-RESOURCE SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RESOURCE CONSTRAINED SCHEDULING belongs to NP for one resource and three processors](three-processor-one-resource-scheduling-2-2.md), and [SAT reduces to RESOURCE CONSTRAINED SCHEDULING for one resource and three processors](sat-dec-poly-many-one-red-three-processo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR ONE-RESOURCE SCHEDULING as a decision problem](three-processor-one-resource-scheduling.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RESOURCE CONSTRAINED SCHEDULING belongs to NP for one resource and three processors](three-processor-one-resource-scheduling-2-2.md)
- [SAT reduces to RESOURCE CONSTRAINED SCHEDULING for one resource and three processors](sat-dec-poly-many-one-red-three-processo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS10] RESOURCE CONSTRAINED SCHEDULING, comment: NP-complete in the strong sense, even if `r = 1` and `m = 3`.
- M. R. Garey and D. S. Johnson, "Complexity results for multiprocessor scheduling under resource constraints", SIAM Journal on Computing 4 (1975), 397-411, doi:10.1137/0204035.
