# BINARY TREE PARTIAL GRID RECOGNITION is NP-complete

The decision problem BINARY TREE PARTIAL GRID RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP](binary-tree-partial-grid-recognition-mem.md), and [SAT reduces to BINARY TREE ∩ PARTIAL GRID RECOGNITION](sat-dec-poly-many-one-red-binary-tree-pa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BINARY TREE PARTIAL GRID RECOGNITION as a decision problem](binary-tree-partial-grid-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BINARY TREE ∩ PARTIAL GRID RECOGNITION belongs to NP](binary-tree-partial-grid-recognition-mem.md)
- [SAT reduces to BINARY TREE ∩ PARTIAL GRID RECOGNITION](sat-dec-poly-many-one-red-binary-tree-pa.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Gregori, "Unit-length embedding of binary trees on a square grid", Information Processing Letters 31 (1989), 167-173, doi:10.1016/0020-0190(89)90118-X.
- V. G. P. de Sá, G. D. da Fonseca, R. C. S. Machado and C. M. H. de Figueiredo, "Complexity dichotomy on partial grid recognition", Theoretical Computer Science 412 (2011), 2370-2379, doi:10.1016/j.tcs.2011.01.018 (arXiv:1006.3541; abstract: deciding whether a graph can be embedded in a grid using only unit-length edges "is NP-complete, even when restricted to binary trees"; Section 2: "The NP-completeness for {1,2,3}-trees (binary trees) was demonstrated by Gregori").
- ISGCI, class "binary tree ∩ partial grid" (gc_848), problem Recognition, NP-complete, citing both.
