# VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [VERTEX COVER on planar graphs of maximum degree 3 belongs to NP](vertex-cover-planar-max-degree-three-mem.md), and [VERTEX COVER reduces to VERTEX COVER on planar graphs of maximum degree 3](vertex-cover-dec-poly-many-one-red-verte.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [VERTEX COVER ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](vertex-cover-planar-max-degree-three-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [VERTEX COVER on planar graphs of maximum degree 3 belongs to NP](vertex-cover-planar-max-degree-three-mem.md)
- [VERTEX COVER reduces to VERTEX COVER on planar graphs of maximum degree 3](vertex-cover-dec-poly-many-one-red-verte.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT1] VERTEX COVER, p. 190, comment ("Equivalent complexity to INDEPENDENT SET with respect to restrictions on G"), and problem [GT20] INDEPENDENT SET, p. 195, comment ("Remains NP-complete for cubic planar graphs [Garey, Johnson, and Stockmeyer, 1976], [Garey and Johnson, 1977a], [Maier and Storer, 1977]").
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1.
- M. R. Garey and D. S. Johnson, "The rectilinear Steiner tree problem is NP-complete", SIAM Journal on Applied Mathematics 32(4) (1977), 826-834, doi:10.1137/0132071.
- B. Mohar, "Face covers and the genus problem for apex graphs", Journal of Combinatorial Theory, Series B 82(1) (2001), 102-117, doi:10.1006/jctb.2000.2026, Theorem 4.1(a).
