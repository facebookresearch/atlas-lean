# PATHWIDTH ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem PATHWIDTH ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](pathwidth-planar-max-degree-three-mem-np.md), and [SAT reduces to PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3](sat-dec-poly-many-one-red-pathwidth-plan.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATHWIDTH ON PLANAR GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](pathwidth-planar-max-degree-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](pathwidth-planar-max-degree-three-mem-np.md)
- [SAT reduces to PATHWIDTH OF PLANAR GRAPHS OF MAXIMUM DEGREE 3](sat-dec-poly-many-one-red-pathwidth-plan.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Monien and I. H. Sudborough, "Min cut is NP-complete for edge weighted trees", Theoretical Computer Science 58 (1988), 209-229, doi:10.1016/0304-3975(88)90028-X (Vertex Separation for planar graphs of maximum vertex degree 3).
- N. G. Kinnersley, "The vertex separation number of a graph equals its path-width", Information Processing Letters 42 (1992), 345-350, doi:10.1016/0020-0190(92)90234-M.
