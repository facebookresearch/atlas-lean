# Total unimodularity of directed and bipartite incidence matrices

The signed vertex–arc incidence matrix of every finite directed graph is totally unimodular, and the unsigned vertex–edge incidence matrix of a finite simple undirected graph is totally unimodular if and only if the graph is bipartite.

1. (**Directed incidence matrices**) Let $D = (V, A)$ be a finite directed graph (allowing parallel arcs and self-loops). Define its incidence matrix $M_D \in \{-1, 0, 1\}^{V \times A}$ by setting $(M_D)_{v, a} = -1$ if $a$ leaves $v$, $+1$ if $a$ enters $v$, and $0$ otherwise (so a self-loop gives a zero column). Then $M_D$ is totally unimodular.

2. (**Undirected incidence matrices**) Let $G = (V, E)$ be a finite simple undirected graph, and let $M_G \in \{0, 1\}^{V \times E}$ be its unsigned incidence matrix, where $(M_G)_{v, e} = 1$ if $v \in e$ and $0$ otherwise. Then $M_G$ is totally unimodular if and only if $G$ is bipartite.

## Proof idea

For (1), take any subset of vertices $R \subseteq V$ and assign the constant signing $s_v = +1$ for all $v \in R$. Every arc column $a = (u, w)$ has sum $0$ (if both or neither of $u, w$ lie in $R$), $-1$ (if only $u \in R$), or $+1$ (if only $w \in R$), so $M_D$ is totally unimodular by the Ghouila–Houri criterion. For (2), if $G$ is bipartite with bipartition $V = L \sqcup R'$, signing $s_v = +1$ on $R \cap L$ and $s_v = -1$ on $R \cap R'$ gives column sums in $\{-1, 0, 1\}$ for every $R \subseteq V$, so $M_G$ is totally unimodular by Ghouila–Houri. Conversely, if $G$ contains an odd cycle $C$ of length $2k + 1 \ge 3$, the $(2k + 1) \times (2k + 1)$ incidence submatrix of $C$ has determinant $\pm 2 \notin \{-1, 0, 1\}$ (expanding along the first row gives $1 + (-1)^{2k} = 2$), so $M_G$ is not totally unimodular.

## Depends on

None.

## Proof depends on

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)
- [A signing criterion for total unimodularity](../../../GraphTheory/matchings-and-flows/flows-on-arc-networks/is-totally-unimodular-of-signing.md)

## Informally uses

- [Ghouila–Houri equicoloring criterion for total unimodularity](ghouila-houri-total-unimodularity-criterion.md)

## Sources

- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 19 (§19.3), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 4, <https://doi.org/10.1007/978-3-319-11008-0>
- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>: Theorem 8.3 (§8.3, p. 139) and Theorem 8.4 (§8.4, p. 144), for the incidence matrix (44) of p. 143, which is $-M_D$ for a directed graph without loops.
