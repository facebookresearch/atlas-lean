# COMPARATIVE CONTAINMENT with unit weights is NP-complete

The COMPARATIVE CONTAINMENT with unit weights decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMPARATIVE CONTAINMENT with unit weights belongs to NP](comparative-containment-unit-weights-mem.md), and [SAT reduces to COMPARATIVE CONTAINMENT with unit weights](sat-dec-poly-many-one-red-comparative-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COMPARATIVE CONTAINMENT with unit weights as a decision problem](comparative-containment-unit-weights-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMPARATIVE CONTAINMENT with unit weights belongs to NP](comparative-containment-unit-weights-mem.md)
- [SAT reduces to COMPARATIVE CONTAINMENT with unit weights](sat-dec-poly-many-one-red-comparative-co.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SP10] COMPARATIVE CONTAINMENT, p. 223, comment: "Remains NP-complete even if all subsets in R and S have weight 1 [Garey and Johnson, ——]" (unpublished; the result and its attribution are those recorded by Garey and Johnson).
