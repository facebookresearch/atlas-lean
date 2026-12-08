# CONNECTED VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem CONNECTED VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED VERTEX COVER on planar graphs of maximum degree 4 belongs to NP](../part-09/connected-vertex-cover-planar-max-degree-4.md), and [SAT reduces to CONNECTED VERTEX COVER on planar graphs of maximum degree 4](../part-09/sat-dec-poly-many-one-red-connected-vert.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONNECTED VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](connected-vertex-cover-planar-max-degree-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED VERTEX COVER on planar graphs of maximum degree 4 belongs to NP](../part-09/connected-vertex-cover-planar-max-degree-4.md)
- [SAT reduces to CONNECTED VERTEX COVER on planar graphs of maximum degree 4](../part-09/sat-dec-poly-many-one-red-connected-vert.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT1] VERTEX COVER, p. 190, comment: "Variation in which the subgraph induced by V' is required to be connected is also NP-complete, even for planar graphs with no vertex degree exceeding 4 [Garey and Johnson, 1977a]".
- M. R. Garey and D. S. Johnson, "The rectilinear Steiner tree problem is NP-complete", SIAM Journal on Applied Mathematics 32(4) (1977), 826-834, doi:10.1137/0132071.
