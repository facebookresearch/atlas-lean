# STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS is NP-complete

The decision problem STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS belongs to NP](star-three-colorability-planar-bipartite-4-2.md), and [SAT reduces to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS](sat-dec-poly-many-one-red-star-three-col.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS as a decision problem](star-three-colorability-planar-bipartite-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS belongs to NP](star-three-colorability-planar-bipartite-4-2.md)
- [SAT reduces to STAR 3-COLORABILITY OF PLANAR BIPARTITE GRAPHS](sat-dec-poly-many-one-red-star-three-col.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. O. Albertson, G. G. Chappell, H. A. Kierstead, A. Kündgen and R. Ramamurthi, "Coloring with no 2-colored $P_4$'s", Electronic Journal of Combinatorics 11(1) (2004), #R26, doi:10.37236/1779 (Definition 2.1; Theorem 7.2).
