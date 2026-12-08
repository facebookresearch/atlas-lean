# GEODETIC SET is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a connected simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a positive integer $K$, decide whether some set $S$ of at most $K$ vertices has every vertex on a shortest path between two vertices of $S$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GEODETIC SET belongs to NP](geodetic-set-mem-np.md), and [SAT reduces to GEODETIC SET](sat-dec-poly-many-one-red-geodetic-set.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GEODETIC SET as a decision problem](geodetic-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GEODETIC SET belongs to NP](geodetic-set-mem-np.md)
- [SAT reduces to GEODETIC SET](sat-dec-poly-many-one-red-geodetic-set.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Atici, "Computational complexity of geodetic set", International Journal of Computer Mathematics 79(5) (2002), 587-591, doi:10.1080/00207160210954.
