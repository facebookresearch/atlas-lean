# WITNESS PUZZLES WITH EDGE HEXAGONS are NP-complete

The decision problem WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP](witness-edge-hexagons-mem-np.md), and [SAT reduces to WITNESS PUZZLES WITH EDGE HEXAGONS](sat-dec-poly-many-one-red-witness-edge-h.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [WITNESS PUZZLES WITH EDGE HEXAGONS as a decision problem](witness-edge-hexagons-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WITNESS PUZZLES WITH EDGE HEXAGONS belongs to NP](witness-edge-hexagons-mem-np.md)
- [SAT reduces to WITNESS PUZZLES WITH EDGE HEXAGONS](sat-dec-poly-many-one-red-witness-edge-h.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Z. Abel, J. Bosboom, M. Coulombe, E. D. Demaine, L. Hamilton, A. Hesterberg, J. Kopinsky, J. Lynch, M. Rudoy and C. Thielen, "Who witnesses The Witness? Finding witnesses in The Witness is hard and sometimes impossible", Theoretical Computer Science 839 (2020), 41-102, doi:10.1016/j.tcs.2020.05.031, Theorem 3.4.
