# DOMINATING SET ON CUBIC PLANAR GRAPHS is NP-complete

The decision problem DOMINATING SET ON CUBIC PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET on planar cubic graphs belongs to NP](part-01/dominating-set-planar-cubic-mem-np.md), and [SAT reduces to DOMINATING SET on planar cubic graphs](part-01/sat-dec-poly-many-one-red-dominating-set-15.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET ON CUBIC PLANAR GRAPHS as a decision problem](dominating-set-planar-cubic-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET on planar cubic graphs belongs to NP](part-01/dominating-set-planar-cubic-mem-np.md)
- [SAT reduces to DOMINATING SET on planar cubic graphs](part-01/sat-dec-poly-many-one-red-dominating-set-15.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 3, DOMINATING SET [GT2]: the class for which NP-completeness was proved is "3-regular planar graphs" (Garey and Johnson, unpublished result (1978) cited in [G&J]; proved independently by T. Kikuno and Y. Kakuda, "The NP-completeness of the dominating set problem in cubic planar graphs", manuscript (1979)), correcting the "planar graphs that are regular of degree 4" of the [GT2] comment.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET.
