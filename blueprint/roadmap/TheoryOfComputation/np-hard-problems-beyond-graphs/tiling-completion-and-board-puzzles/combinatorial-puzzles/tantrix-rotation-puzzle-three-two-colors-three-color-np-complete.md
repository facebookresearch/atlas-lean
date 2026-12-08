# 3-TRP is NP-complete

The decision problem 3-TRP (the three-color Tantrix rotation puzzle) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [The three-color Tantrix rotation puzzle (3-TRP) belongs to NP](three-color-mem-np.md), and [SAT reduces to The three-color Tantrix rotation puzzle (3-TRP)](sat-dec-poly-many-one-red-three-color.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-TRP as a decision problem](tantrix-rotation-puzzle-three-two-colors-three-color-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [The three-color Tantrix rotation puzzle (3-TRP) belongs to NP](three-color-mem-np.md)
- [SAT reduces to The three-color Tantrix rotation puzzle (3-TRP)](sat-dec-poly-many-one-red-three-color.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Baumeister and J. Rothe, "The three-color and two-color Tantrix rotation puzzle problems are NP-complete via parsimonious reductions", Information and Computation 207 (2009), 1119-1139, doi:10.1016/j.ic.2009.03.001 (arXiv:0711.1827).
