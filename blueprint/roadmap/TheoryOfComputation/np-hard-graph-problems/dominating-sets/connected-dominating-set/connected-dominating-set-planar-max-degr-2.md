# CONNECTED DOMINATING SET on planar graphs of maximum degree 4 is NP-complete

The CONNECTED DOMINATING SET on planar graphs of maximum degree 4 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED DOMINATING SET on planar graphs of maximum degree 4 belongs to NP](connected-dominating-set-planar-max-degr-2-2.md), and [SAT reduces to CONNECTED DOMINATING SET on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-connected-domi-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONNECTED DOMINATING SET on planar graphs of maximum degree 4 as a decision problem](connected-dominating-set-planar-max-degr.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED DOMINATING SET on planar graphs of maximum degree 4 belongs to NP](connected-dominating-set-planar-max-degr-2-2.md)
- [SAT reduces to CONNECTED DOMINATING SET on planar graphs of maximum degree 4](sat-dec-poly-many-one-red-connected-domi-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET, p. 190, comment ("Variation in which the subgraph induced by V' is required to be connected is also NP-complete", credited there to [Garey and Johnson, unpublished]).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 5(1) (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 3 (records that the unpublished 1978 result of Garey and Johnson covers CONNECTED DOMINATING SET on "planar graphs with maximum degree 4"; the original proof was not available).
