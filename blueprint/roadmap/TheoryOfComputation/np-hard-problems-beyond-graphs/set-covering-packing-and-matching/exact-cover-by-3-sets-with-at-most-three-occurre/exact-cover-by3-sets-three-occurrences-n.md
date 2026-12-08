# EXACT COVER BY 3-SETS with at most three occurrences per element is NP-complete

The decision problem EXACT COVER BY 3-SETS with at most three occurrences per element belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP](exact-cover-by3-sets-three-occurrences-m.md), and [SAT reduces to EXACT COVER BY 3-SETS with at most three occurrences per element](sat-dec-poly-many-one-red-exact-cover-by.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EXACT COVER BY 3-SETS with at most three occurrences per element as a decision problem](exact-cover-by3-sets-three-occurrences-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXACT COVER BY 3-SETS with at most three occurrences per element belongs to NP](exact-cover-by3-sets-three-occurrences-m.md)
- [SAT reduces to EXACT COVER BY 3-SETS with at most three occurrences per element](sat-dec-poly-many-one-red-exact-cover-by.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 221, problem [SP2] EXACT COVER BY 3-SETS (X3C) (comment: remains NP-complete if no element occurs in more than three subsets [Garey and Johnson, unpublished]).
- T. F. Gonzalez, "Clustering to minimize the maximum intercluster distance", Theoretical Computer Science 38 (1985), 293-306, doi:10.1016/0304-3975(85)90224-5 (NP-completeness when every element occurs in exactly three subsets).
