# Treewidth of a conjunctive query

For a conjunctive query $Q = \mathrm{Answer}(\bar x) \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n)$, whose terms are variables or constants, the Gaifman
graph of $Q$ is the undirected graph whose vertices are the variables that occur in some $\bar u_i$ and do not occur
in the head tuple $\bar x$, with an edge between two distinct such variables when they occur together in some
$\bar u_i$; constants give no vertices. The treewidth $\mathrm{tw}(Q)$ of $Q$ is the treewidth of its Gaifman graph, an integer, with $\mathrm{tw}(Q) = -1$ when the Gaifman graph has no vertices, and for $k \ge 1$, $\mathrm{TW}(k)$ is
the class of conjunctive queries of treewidth at most $k$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the definition of the Gaifman graph of a conjunctive query (pp. 179–180) and Definition 21.9 (p. 180).
