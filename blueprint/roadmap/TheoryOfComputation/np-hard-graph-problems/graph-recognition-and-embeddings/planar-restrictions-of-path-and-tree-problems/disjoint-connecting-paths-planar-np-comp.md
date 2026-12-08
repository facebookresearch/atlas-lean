# DISJOINT CONNECTING PATHS FOR PLANAR GRAPHS is NP-complete

The decision problem DISJOINT CONNECTING PATHS FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISJOINT CONNECTING PATHS for planar graphs belongs to NP](disjoint-connecting-paths-planar-mem-np.md), and [SAT reduces to DISJOINT CONNECTING PATHS for planar graphs](sat-dec-poly-many-one-red-disjoint-conne.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DISJOINT CONNECTING PATHS FOR PLANAR GRAPHS as a decision problem](disjoint-connecting-paths-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISJOINT CONNECTING PATHS for planar graphs belongs to NP](disjoint-connecting-paths-planar-mem-np.md)
- [SAT reduces to DISJOINT CONNECTING PATHS for planar graphs](sat-dec-poly-many-one-red-disjoint-conne.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND40] DISJOINT CONNECTING PATHS, p. 217, comment ("Remains NP-complete for planar graphs [Lynch, 1974], [Lynch, 1975]").
- J. F. Lynch, "The equivalence of theorem proving and the interconnection problem", ACM SIGDA Newsletter 5(3) (1975), 31-36, doi:10.1145/1061425.1061430.
