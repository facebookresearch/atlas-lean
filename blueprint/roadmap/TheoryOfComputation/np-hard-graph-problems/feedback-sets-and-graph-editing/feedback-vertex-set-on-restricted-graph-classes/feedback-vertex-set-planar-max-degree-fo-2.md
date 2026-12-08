# FEEDBACK VERTEX SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem FEEDBACK VERTEX SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on planar graphs of maximum degree 4 belongs to NP](feedback-vertex-set-planar-max-degree-fo-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-feedback-verte-9.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](feedback-vertex-set-planar-max-degree-fo.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on planar graphs of maximum degree 4 belongs to NP](feedback-vertex-set-planar-max-degree-fo-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-feedback-verte-9.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. Speckenmeyer, "On feedback vertex sets and nonseparating independent sets in cubic graphs", Journal of Graph Theory 12(3) (1988), 405-412, doi:10.1002/jgt.3190120311.
- T. Bai, Y. Cao and M. Xiao, "Feedback set problems on bounded-degree (planar) graphs", arXiv:2605.11407 (2026), Section 1 (records that Speckenmeyer, and independently two other groups, settled the undirected problem on planar graphs of maximum degree four in the 1980s).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (undirected version in the comment).
- ISGCI (https://www.graphclasses.org/classes/gc_909.html), problem "Feedback vertex set" on planar graphs of maximum degree 4: NP-complete, with the attribution to Speckenmeyer (1988).
