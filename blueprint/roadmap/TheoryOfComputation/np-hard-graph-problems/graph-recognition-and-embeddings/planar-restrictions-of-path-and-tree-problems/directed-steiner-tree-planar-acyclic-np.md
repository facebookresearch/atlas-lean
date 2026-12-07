# DIRECTED STEINER TREE FOR PLANAR ACYCLIC DIGRAPHS is NP-complete

The decision problem DIRECTED STEINER TREE FOR PLANAR ACYCLIC DIGRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED STEINER TREE in planar acyclic graphs with equal weights belongs to NP](directed-steiner-tree-planar-acyclic-mem.md), and [SAT reduces to DIRECTED STEINER TREE in planar acyclic graphs with equal weights](sat-dec-poly-many-one-red-directed-stein.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DIRECTED STEINER TREE FOR PLANAR ACYCLIC DIGRAPHS as a decision problem](directed-steiner-tree-planar-acyclic-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED STEINER TREE in planar acyclic graphs with equal weights belongs to NP](directed-steiner-tree-planar-acyclic-mem.md)
- [SAT reduces to DIRECTED STEINER TREE in planar acyclic graphs with equal weights](sat-dec-poly-many-one-red-directed-stein.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160, doi:10.1016/0196-6774(84)90045-2, Section 1, STEINER TREE IN GRAPHS [ND12]: the directed version "is NP-complete even for acyclic planar graphs with all edge weights equal", credited to J. S. Provan, "A polynomial algorithm for the Steiner tree problem on terminal-planar graphs", Report No. UNC/ORSA/TR-83/10, University of North Carolina, Chapel Hill (1983).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND12] STEINER TREE IN GRAPHS.
