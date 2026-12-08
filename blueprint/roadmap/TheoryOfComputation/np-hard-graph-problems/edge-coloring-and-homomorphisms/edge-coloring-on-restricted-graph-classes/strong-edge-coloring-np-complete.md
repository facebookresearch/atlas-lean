# STRONG EDGE COLORING is NP-complete

The decision problem STRONG EDGE COLORING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRONG EDGE COLORING belongs to NP](strong-edge-coloring-mem-np.md), and [SAT reduces to STRONG EDGE COLORING](sat-dec-poly-many-one-red-strong-edge-co.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STRONG EDGE COLORING as a decision problem](strong-edge-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRONG EDGE COLORING belongs to NP](strong-edge-coloring-mem-np.md)
- [SAT reduces to STRONG EDGE COLORING](sat-dec-poly-many-one-red-strong-edge-co.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Mahdian, "On the computational complexity of strong edge coloring", Discrete Applied Mathematics 118 (2002), 239-248, doi:10.1016/S0166-218X(01)00237-2.
- H. Hocquard, P. Ochem and P. Valicov, "Strong edge-colouring and induced matchings", Information Processing Letters 113 (2013), 836-843, doi:10.1016/j.ipl.2013.07.026.
