# LIST COLORING is NP-complete

The LIST COLORING decision problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LIST COLORING belongs to NP](list-coloring-mem-np.md), and [3-COLOR reduces to LIST COLORING](col3-dec-poly-many-one-red-list-coloring.md), a reduction in the direction from 3-COLOR to this problem. Since 3-COLOR is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The LIST COLORING decision problem](list-coloring-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LIST COLORING belongs to NP](list-coloring-mem-np.md)
- [3-COLOR reduces to LIST COLORING](col3-dec-poly-many-one-red-list-coloring.md)
- [3-COLOR is NP-complete](../graph-3-coloring/part-09/col3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Jan Kratochvíl and Zsolt Tuza, "Algorithmic complexity of list colorings", Discrete Applied Mathematics, 1994.
