# The terminal MST is a 2-approximation for metric Steiner tree

Let $V$ be a finite set with a nonnegative symmetric cost $d$, zero on the diagonal and satisfying the triangle inequality, and let $R \subseteq V$ be a nonempty set of terminals. The cost of a graph is the sum of $d$ over its edges. Then a minimum spanning tree of the complete graph on $R$ with costs $d$ exists, and so does a minimum Steiner tree: a tree on some $S$ with $R \subseteq S \subseteq V$ whose cost is at most that of every tree on any such $S$, which may use other (Steiner) points. Every minimum spanning tree of the complete graph on $R$ costs at most twice the cost of every tree on any $S \supseteq R$, in particular at most twice the minimum cost of a tree connecting $R$.

## Proof sketch

Double an optimal Steiner tree to get a closed walk visiting all terminals of cost $2\,\mathrm{OPT}$; shortcutting Steiner points and repeated terminals gives a spanning tree (indeed a Hamiltonian path) on $R$ of no larger cost.

## Sources

- E. N. Gilbert and H. O. Pollak, "Steiner Minimal Trees", SIAM Journal on Applied Mathematics 16(1), 1968.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
