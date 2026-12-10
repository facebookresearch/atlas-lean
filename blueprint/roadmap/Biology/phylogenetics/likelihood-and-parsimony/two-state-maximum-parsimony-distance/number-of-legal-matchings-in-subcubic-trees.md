# Number of legal matchings in subcubic trees

This page asks how many legal matchings a tree with a given number of nodes and maximum degree 3 can have. Such trees include the core trees of binary phylogenetic trees, whose legal matchings serve in computing the two-state maximum parsimony distance.

**Setting.** Let $S$ be a tree, not necessarily phylogenetic, with $m$ nodes, each of degree at most $3$. A *matching* $M$ in $S$ is a set of edges no two of which share an endpoint; it is *legal* if $S - M$ (the forest left after deleting the edges of $M$) has no component consisting of a single edge joined to two edges of $M$, that is, a single edge each of whose two endpoints is also an endpoint of an edge of $M$. The core tree $T_c$ of an unrooted binary phylogenetic tree $T$, obtained by removing all leaves of $T$, is such a tree. A quantity is $O(\alpha^m)$ if it is at most a constant times $\alpha^m$ for all $m$.

**Theorem.** The maximum number of legal matchings in a tree with $m$ nodes and maximum degree $3$ is $O(\alpha^m)$ with $\alpha = (13384 + 8\sqrt{2793745})^{1/22} \approx 1.5895$.

## Expansion

Counting matchings by a recursion over rooted subtrees bounds the search space, and the same recursion enumerates the candidates.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Theorem 6.
