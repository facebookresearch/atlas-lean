# Total unimodularity of directed and bipartite incidence matrices

The signed vertex–arc incidence matrix of every finite directed graph is totally unimodular, and the unsigned vertex–edge incidence matrix of a finite simple undirected graph is totally unimodular if and only if the graph is bipartite. A real matrix is totally unimodular when each of its square submatrices has determinant $0$, $1$ or $-1$.

1. (**Directed incidence matrices**) Let $D = (V, A)$ be a finite directed graph (allowing parallel arcs and self-loops). Define its incidence matrix $M_D \in \{-1, 0, 1\}^{V \times A}$ by setting $(M_D)_{v, a} = -1$ if $a$ leaves $v$ and does not enter it, $+1$ if $a$ enters $v$ and does not leave it, and $0$ otherwise (so a self-loop gives a zero column). Then $M_D$ is totally unimodular.

2. (**Undirected incidence matrices**) Let $G = (V, E)$ be a finite simple undirected graph, and let $M_G \in \{0, 1\}^{V \times E}$ be its unsigned incidence matrix, with one column for each edge, where $(M_G)_{v, e} = 1$ if $v \in e$ and $0$ otherwise. Then $M_G$ is totally unimodular if and only if $G$ is bipartite.

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 19 (§19.3), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 4, <https://doi.org/10.1007/978-3-319-11008-0>
- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23, 2017: Theorem 8.4 (§8.4, p. 144) for item 1, stated for the incidence matrix (44) of p. 143, which is $-M_D$ for a directed graph without loops; and Theorem 8.3 (§8.3, p. 139) for item 2. The case of loops is derived here.
