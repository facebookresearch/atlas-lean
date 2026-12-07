# EMBEDDING BINARY TREES IN A DEFECTIVE GRID is NP-complete

The EMBEDDING BINARY TREES IN A DEFECTIVE GRID decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EMBEDDING BINARY TREES IN A DEFECTIVE GRID belongs to NP](binary-tree-defective-grid-embedding-mem.md), and [SAT reduces to EMBEDDING BINARY TREES IN A DEFECTIVE GRID](sat-dec-poly-many-one-red-binary-tree-de.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EMBEDDING BINARY TREES IN A DEFECTIVE GRID as a decision problem](binary-tree-defective-grid-embedding-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EMBEDDING BINARY TREES IN A DEFECTIVE GRID belongs to NP](binary-tree-defective-grid-embedding-mem.md)
- [SAT reduces to EMBEDDING BINARY TREES IN A DEFECTIVE GRID](sat-dec-poly-many-one-red-binary-tree-de.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, update to MINIMUM AREA EMBEDDING OF PLANAR GRAPHS (reference: P. J. Varman and D. S. Fussell, "Realizing fault-tolerant binary trees in VLSI", Proc. 20th Ann. Allerton Conf. on Communication, Control, and Computing (1982), 1008-1017).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 89-99, doi:10.1016/0196-6774(82)90011-6, problem [6] MINIMUM AREA EMBEDDING OF PLANAR GRAPHS (definition of a grid embedding).
