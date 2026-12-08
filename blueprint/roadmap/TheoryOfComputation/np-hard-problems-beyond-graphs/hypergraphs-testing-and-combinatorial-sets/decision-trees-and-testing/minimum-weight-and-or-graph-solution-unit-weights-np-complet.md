# MINIMUM WEIGHT AND/OR GRAPH SOLUTION is NP-complete with unit weights

The decision problem MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM WEIGHT AND/OR GRAPH SOLUTION belongs to NP with unit weights](minimum-weight-and-or-graph-solution-uni-2.md), and [SAT reduces to MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights](sat-dec-poly-many-one-red-minimum-weight.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights as a decision problem](minimum-weight-and-or-graph-solution-unit-weights-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM WEIGHT AND/OR GRAPH SOLUTION belongs to NP with unit weights](minimum-weight-and-or-graph-solution-uni-2.md)
- [SAT reduces to MINIMUM WEIGHT AND/OR GRAPH SOLUTION with unit weights](sat-dec-poly-many-one-red-minimum-weight.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS16] MINIMUM WEIGHT AND/OR GRAPH SOLUTION (p. 283), comment "Remains NP-complete even if w(a) = 1 for all a ∈ A" (credited there to Garey and Johnson, unpublished).
