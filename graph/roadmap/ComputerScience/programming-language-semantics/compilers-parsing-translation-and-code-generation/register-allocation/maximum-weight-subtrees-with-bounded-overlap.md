# Maximum-weight subtree selection with bounded overlap

Fix an integer $r\ge 0$. Let $T$ be a finite nonempty tree and $(T_v)_{v\in I}$ a finite indexed family of nonempty subtrees of $T$, given by their vertex sets, with a weight $w(v)>0$ for each index $v$. A set $U\subseteq I$ is feasible when each vertex of $T$ lies in at most $r$ of the subtrees $T_v$ with $v\in U$. There is an algorithm that returns a feasible $U$ with the largest value of $\sum_{v\in U}w(v)$.

For fixed $r$ the number of arithmetic operations and comparisons is polynomial in the size of the tree and of the family. For rational weights written in binary, the algorithm takes polynomial time in the length of the full input.

## Depends on

- [Subtree intersection graph](subtree-intersection-graph.md): indexed families of subtrees of a tree.

## Proof depends on

None.

## Expansion

A good expansion first compares the statement with the proof of Theorem 4 of the paper cited below, where the largest weight that can be kept is computed bottom up over the points of the tree. It then states on separate pages:

- the table indexed by a tree vertex and a set of at most $r$ subtrees through it, with the weight of each subtree counted at its highest vertex, and its recurrence over the children of the vertex;
- the agreement of the chosen sets across each edge of the tree, which gives one decision for each subtree;
- the number of table entries and the size of the numbers in them.

## Sources

- F. Bouchez, A. Darte and F. Rastello, "On the complexity of spill everywhere under SSA form", *Proceedings of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers, and Tools for Embedded Systems (LCTES 2007)*, ACM, 2007, pp. 103–112, doi:10.1145/1254766.1254782, author copy arXiv:0710.3642v1 <https://arxiv.org/abs/0710.3642>, Section 3, the proof of Theorem 4 (numbering of the PDF) (not read; unverified).
