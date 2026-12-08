# PRECOLORING EXTENSION is NP-complete

The decision problem PRECOLORING EXTENSION lies in
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECOLORING EXTENSION belongs to NP](precoloring-extension-mem-np.md), and [3-COLOR reduces to PRECOLORING EXTENSION](col3-dec-poly-many-one-red-precoloring-e.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRECOLORING EXTENSION as a decision problem](precoloring-extension-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECOLORING EXTENSION belongs to NP](precoloring-extension-mem-np.md)
- [3-COLOR reduces to PRECOLORING EXTENSION](col3-dec-poly-many-one-red-precoloring-e.md)
- [3-COLOR is NP-complete](../graph-3-coloring/part-09/col3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Miklós Biró, Mihály Hujter, and Zsolt Tuza, "Precoloring extension. I. Interval graphs", Discrete Mathematics 100 (1992), 267-279 (NP-completeness on interval graphs, hence on general graphs); hardness also follows directly from Garey-Johnson CHROMATIC NUMBER (GT4) by taking the precoloring to be empty.
