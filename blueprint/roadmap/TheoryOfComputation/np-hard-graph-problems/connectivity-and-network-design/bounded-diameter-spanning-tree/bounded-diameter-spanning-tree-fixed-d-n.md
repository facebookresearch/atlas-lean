# BOUNDED DIAMETER SPANNING TREE is NP-complete for every fixed $D \ge 4$, even with edge weights 1 or 2

For every natural number $D \ge 4$, the BOUNDED DIAMETER SPANNING TREE with edge weights 1 or 2 decision problem with diameter bound $D$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED DIAMETER SPANNING TREE belongs to NP for every fixed `D ≥ 4`, even with edge weights 1 or 2](bounded-diameter-spanning-tree-fixed-d-m.md), and [SAT reduces to BOUNDED DIAMETER SPANNING TREE for every fixed `D ≥ 4`, even with edge weights 1 or 2](sat-dec-poly-many-one-red-bounded-diamet.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED DIAMETER SPANNING TREE with a fixed diameter bound and weights 1 or 2 as a decision problem](bounded-diameter-spanning-tree-fixed-dde.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED DIAMETER SPANNING TREE belongs to NP for every fixed `D ≥ 4`, even with edge weights 1 or 2](bounded-diameter-spanning-tree-fixed-d-m.md)
- [SAT reduces to BOUNDED DIAMETER SPANNING TREE for every fixed `D ≥ 4`, even with edge weights 1 or 2](sat-dec-poly-many-one-red-bounded-diamet.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND4] BOUNDED DIAMETER SPANNING TREE, p. 206, comment ("Remains NP-complete for any fixed D ≥ 4, even if all edge weights are either 1 or 2"; reference: [Garey and Johnson, unpublished], transformation from EXACT COVER BY 3-SETS).
