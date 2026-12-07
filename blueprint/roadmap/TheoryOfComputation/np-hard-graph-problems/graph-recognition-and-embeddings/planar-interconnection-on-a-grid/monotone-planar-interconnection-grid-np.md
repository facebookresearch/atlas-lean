# PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths is NP-complete

The decision problem PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Johnson, NP-completeness column (tenth edition, 1984), update to PLANAR INTERCONNECTION ON A GRID, crediting Karplus (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths belongs to NP](monotone-planar-interconnection-grid-mem.md), and [SAT reduces to PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths](sat-dec-poly-many-one-red-monotone-plana.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths](monotone-planar-interconnection-grid-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths belongs to NP](monotone-planar-interconnection-grid-mem.md)
- [SAT reduces to PLANAR INTERCONNECTION ON A GRID with horizontally monotone paths](sat-dec-poly-many-one-red-monotone-plana.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
