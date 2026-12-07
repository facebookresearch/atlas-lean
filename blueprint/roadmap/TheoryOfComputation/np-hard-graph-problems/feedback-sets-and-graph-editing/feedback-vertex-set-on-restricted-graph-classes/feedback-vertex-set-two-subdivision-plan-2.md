# FEEDBACK VERTEX SET ON PLANAR 2-SUBDIVISIONS is NP-complete

The decision problem FEEDBACK VERTEX SET ON PLANAR 2-SUBDIVISIONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs belongs to NP](feedback-vertex-set-two-subdivision-plan-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs](sat-dec-poly-many-one-red-feedback-verte-14.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON PLANAR 2-SUBDIVISIONS as a decision problem](feedback-vertex-set-two-subdivision-plan.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs belongs to NP](feedback-vertex-set-two-subdivision-plan-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on 2-subdivision ∩ planar graphs](sat-dec-poly-many-one-red-feedback-verte-14.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), pp. 191-192, problem [GT7] FEEDBACK VERTEX SET, comment: "The corresponding problem for undirected graphs is also NP-complete".
- E. Speckenmeyer, "On feedback vertex sets and nonseparating independent sets in cubic graphs", Journal of Graph Theory 12(3) (1988), 405-412, doi:10.1002/jgt.3190120311 (NP-complete on planar graphs of maximum degree 4).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_675` (2-subdivision ∩ planar, https://www.graphclasses.org/classes/gc_675.html), problem Feedback vertex set: NP-complete, with its note 1648 (communicated by P. Irzhavsky): the 2-subdivision of a graph has a feedback vertex set of size `k` iff the graph does, and the reduction maintains planarity.
