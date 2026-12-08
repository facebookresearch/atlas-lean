# PARTITION INTO TRIANGLES FOR PLANAR GRAPHS is NP-complete

The decision problem PARTITION INTO TRIANGLES FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO TRIANGLES belongs to NP for planar graphs](partition-into-triangles-planar-mem-np.md), and [SAT reduces to PARTITION INTO TRIANGLES for planar graphs](sat-dec-poly-many-one-red-partition-into-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO TRIANGLES FOR PLANAR GRAPHS as a decision problem](partition-into-triangles-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO TRIANGLES belongs to NP for planar graphs](partition-into-triangles-planar-mem-np.md)
- [SAT reduces to PARTITION INTO TRIANGLES for planar graphs](sat-dec-poly-many-one-red-partition-into-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT11] PARTITION INTO TRIANGLES.
- D. S. Johnson, "The NP-completeness column: an ongoing guide" (tenth edition), Journal of Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2 (update to [GT11]: "NP-complete for planar graphs [4,22]").
- F. Berman, D. Johnson, T. Leighton, P. W. Shor and L. Snyder, "Generalized planar matching", Journal of Algorithms 11 (1990), 153-184, doi:10.1016/0196-6774(90)90001-U.
- M. E. Dyer and A. M. Frieze, "Planar 3DM is NP-complete", Journal of Algorithms 7 (1986), 174-184, doi:10.1016/0196-6774(86)90002-7.
