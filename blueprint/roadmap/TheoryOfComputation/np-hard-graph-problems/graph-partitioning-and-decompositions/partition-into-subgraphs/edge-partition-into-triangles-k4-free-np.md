# EDGE PARTITION INTO TRIANGLES FOR K4-FREE GRAPHS is NP-complete

The decision problem EDGE PARTITION INTO TRIANGLES FOR K4-FREE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs belongs to NP](edge-partition-into-triangles-k4-free-me.md), and [SAT reduces to EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs](sat-dec-poly-many-one-red-edge-partition.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EDGE PARTITION INTO TRIANGLES FOR K4-FREE GRAPHS as a decision problem](edge-partition-into-triangles-k4-free-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs belongs to NP](edge-partition-into-triangles-k4-free-me.md)
- [SAT reduces to EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs](sat-dec-poly-many-one-red-edge-partition.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982), 182-195, doi:10.1016/0196-6774(82)90018-9 (problem [1] EDGE-PARTITION INTO TRIANGLES and its comment).
- I. Holyer, "The NP-completeness of some edge-partition problems", SIAM Journal on Computing 10 (1981), 713-717, doi:10.1137/0210054.
- C. J. Colbourn, "The complexity of completing partial Latin squares", Discrete Applied Mathematics 8 (1984), 25-30, doi:10.1016/0166-218X(84)90075-1.
