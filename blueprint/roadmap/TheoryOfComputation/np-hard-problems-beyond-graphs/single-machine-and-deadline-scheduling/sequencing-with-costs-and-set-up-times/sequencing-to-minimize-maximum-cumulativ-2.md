# SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST WITH COSTS IN −1, 0 AND 1 is NP-complete

The decision problem SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST WITH COSTS IN −1, 0 AND 1 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST belongs to NP with costs in `{-1, 0, 1}`](sequencing-to-minimize-maximum-cumulativ-2-2.md), and [SAT reduces to SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST with costs in `{-1, 0, 1}`](sat-dec-poly-many-one-red-sequencing-to.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST WITH COSTS IN −1, 0 AND 1 as a decision problem](sequencing-to-minimize-maximum-cumulativ.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST belongs to NP with costs in `{-1, 0, 1}`](sequencing-to-minimize-maximum-cumulativ-2-2.md)
- [SAT reduces to SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST with costs in `{-1, 0, 1}`](sat-dec-poly-many-one-red-sequencing-to.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS7] SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST, p. 238 (comment: "Remains NP-complete even if `c(t) ∈ {-1, 0, 1}` for all `t ∈ T`"; reference: [Abdel-Wahab, 1976], transformation from REGISTER SUFFICIENCY).
- H. M. Abdel-Wahab, *Scheduling with Applications to Register Allocation and Deadlock Problems*, Ph.D. thesis, University of Waterloo (1976) (not available to this formalization).
