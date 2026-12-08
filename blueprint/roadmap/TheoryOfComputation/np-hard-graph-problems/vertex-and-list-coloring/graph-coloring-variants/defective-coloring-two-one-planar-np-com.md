# (2, 1)-DEFECTIVE COLORING OF PLANAR GRAPHS is NP-complete

The decision problem (2, 1)-DEFECTIVE COLORING OF PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [(2,1)-DEFECTIVE COLORING of planar graphs belongs to NP](defective-coloring-two-one-planar-mem-np.md), and [SAT reduces to (2,1)-DEFECTIVE COLORING of planar graphs](sat-dec-poly-many-one-red-defective-colo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [(2, 1)-DEFECTIVE COLORING OF PLANAR GRAPHS as a decision problem](defective-coloring-two-one-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [(2,1)-DEFECTIVE COLORING of planar graphs belongs to NP](defective-coloring-two-one-planar-mem-np.md)
- [SAT reduces to (2,1)-DEFECTIVE COLORING of planar graphs](sat-dec-poly-many-one-red-defective-colo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. J. Cowen, W. Goddard and C. E. Jesurum, "Defective coloring revisited", Journal of Graph Theory 24(3) (1997), 205-219, doi:10.1002/(SICI)1097-0118(199703)24:3<205::AID-JGT2>3.0.CO;2-T (abstract: "the (2, 1)-coloring and the (3, 1)-coloring problems are NP-complete even for planar graphs").
