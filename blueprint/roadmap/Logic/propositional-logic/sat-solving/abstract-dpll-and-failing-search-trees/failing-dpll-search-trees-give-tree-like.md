# Failing DPLL search trees give tree-like resolution refutations

Let $F$ be a CNF formula in which $n$ distinct variables occur. A *failing DPLL search tree* for $F$ is a finite binary tree whose nodes carry
partial assignments, the root the empty one. An inner node either branches on an unassigned variable $x$, with children extending
its assignment by $x = \mathrm{true}$ and $x = \mathrm{false}$, or performs unit propagation, with one child extending its assignment by the
literal that makes a unit clause true. Every leaf's assignment falsifies a clause of $F$.

If such a tree has $s$ leaves, then $F$ has a tree-like resolution refutation, with weakening, with at most $2s(n+1) - 1$ nodes, which is $O(s \cdot n)$ for $n \ge 1$.

## Sources

- J. Nordström, "On the interplay between proof complexity and SAT solving", *ACM SIGLOG News* 2(3):19–44, 2015, <https://jakobnordstrom.se/docs/publications/InterplayProofCplxSAT.pdf>: Section 3 (the DPLL method, unit propagation, and the search tree read as a tree-like resolution refutation).
- P. Beame, H. Kautz and A. Sabharwal, "Towards understanding and harnessing the potential of clause learning", *Journal of Artificial Intelligence Research* 22:319–351, 2004, <https://arxiv.org/abs/1107.0044>: Section 1 (a DPLL trace converts to a tree-like resolution proof of the same size). Neither source states the explicit bound.
