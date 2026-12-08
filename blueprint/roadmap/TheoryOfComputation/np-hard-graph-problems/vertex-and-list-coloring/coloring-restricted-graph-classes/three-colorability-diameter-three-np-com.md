# 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 is NP-complete

The decision problem 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 belongs to NP](three-colorability-diameter-three-mem-np.md), and [SAT reduces to 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3](sat-dec-poly-many-one-red-three-colorabi-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 as a decision problem](three-colorability-diameter-three-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 belongs to NP](three-colorability-diameter-three-mem-np.md)
- [SAT reduces to 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3](sat-dec-poly-many-one-red-three-colorabi-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. B. Mertzios and P. G. Spirakis, "Algorithms and almost tight results for 3-colorability of small diameter graphs", Algorithmica 74(1) (2016), 385-414, doi:10.1007/s00453-014-9949-6 (Theorem 6: 3-coloring is NP-complete on triangle-free graphs with diameter 3 and radius 2).
