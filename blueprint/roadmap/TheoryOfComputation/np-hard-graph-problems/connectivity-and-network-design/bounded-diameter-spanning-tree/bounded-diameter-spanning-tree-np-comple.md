# BOUNDED DIAMETER SPANNING TREE is NP-complete

The BOUNDED DIAMETER SPANNING TREE decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOUNDED DIAMETER SPANNING TREE belongs to NP](bounded-diameter-spanning-tree-mem-np.md), and [SAT reduces to BOUNDED DIAMETER SPANNING TREE](sat-dec-poly-many-one-red-bounded-diamet-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BOUNDED DIAMETER SPANNING TREE as a decision problem](bounded-diameter-spanning-tree-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOUNDED DIAMETER SPANNING TREE belongs to NP](bounded-diameter-spanning-tree-mem-np.md)
- [SAT reduces to BOUNDED DIAMETER SPANNING TREE](sat-dec-poly-many-one-red-bounded-diamet-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND4] BOUNDED DIAMETER SPANNING TREE, p. 206 (reference: [Garey and Johnson, unpublished], transformation from EXACT COVER BY 3-SETS).
