# Spill everywhere with few registers on chordal graphs

For every fixed number $r$ of registers, the [spill everywhere problem](the-spill-everywhere-problem.md) without holes is solvable in polynomial time on chordal graphs, even with arbitrary weights.

**Proof idea.** Represent the chordal graph as the intersection graph of subtrees of a tree and compute, by dynamic programming bottom up over the points of the tree, for each set of at most $r$ variables kept in registers at a point, the maximum weight of the variables that can be kept in the subtree below it. There are polynomially many such sets for fixed $r$.

## Depends on

- [The spill everywhere problem](the-spill-everywhere-problem.md)

## Proof depends on

- [Perfect elimination orders and chordal graphs](perfect-elimination-orders-and-chordal-graphs.md)

## Expansion

- Prove that a graph has a perfect elimination order, that is, it is [chordal](perfect-elimination-orders-and-chordal-graphs.md), if and only if it is the intersection graph of a family of subtrees of a tree, as shown by F. Gavril, *The intersection graphs of subtrees in trees are exactly the chordal graphs*, Journal of Combinatorial Theory, Series B 16(1):47–56, 1974 (used without proof in Bouchez, Darte and Rastello, 2007, arXiv:0710.3642v1, Section 1.1 and the proof of Theorem 4, citing M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 1980, Theorem 4.8 and p. 92).

## Sources

- F. Bouchez, A. Darte and F. Rastello, "On the complexity of spill everywhere under SSA form", *Proceedings of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers, and Tools for Embedded Systems (LCTES 2007)*, ACM, 2007, pp. 103–112, doi:10.1145/1254766.1254782, author copy with the same theorem numbering arXiv:0710.3642v1 <https://arxiv.org/abs/0710.3642>, Section 3, Theorem 4 (dynamic programming on non-spilled variables) with its proof, and the remark that M. Yannakakis and F. Gavril (1987) proved the same result.
