# Reticulation number of k-semi-directed networks

This page concerns the mixed graph that results from the semi-deorientation of a phylogenetic network with one or more roots. It asks how the reticulation number of that graph can be read off from its numbers of vertices, edges and arcs, and from the number of roots.

**Setting.** Write $d(v)$ for the degree and $d^-(v)$ for the in-degree of a vertex. A network with $k\ge1$ roots is a directed acyclic graph with exactly $k$ roots (vertices of in-degree $0$) whose leaves are labelled by taxa, such that $d(v)\ne2$ for every non-root vertex $v$ and $d^-(v)\in\{0,1,d(v)-1\}$ for every vertex $v$. A network with a single root is a rooted phylogenetic network. Reticulations are vertices of in-degree at least $2$, so a reticulation has exactly one outgoing arc.

The *semi-deorientation* of such a network replaces every arc $(u,v)$ whose head has in-degree $1$ by an undirected edge $\{u,v\}$ and suppresses each root of degree $2$. Only arcs into reticulations keep their direction. The result is a mixed graph $N=(V,E,A)$ with vertex set $V$, edge set $E$ and arc set $A$. Here $|V|$, $|E|$ and $|A|$ are the numbers of vertices, edges and arcs. A *semi-directed network* is the semi-deorientation of a rooted phylogenetic network. The *reticulation number* of $N$ is $\sum_r (d^-(r)-1)$, where the sum runs over the reticulations $r$ of $N$.

**Theorem.** For a mixed graph $N$ and an integer $k$, if $N=(V,E,A)$ is the semi-deorientation of a network with $k\ge 1$ roots, its reticulation number is $|E|+|A|-|V|+k$; for a semi-directed network ($k=1$) it is $|E|+|A|-|V|+1$.

## Expansion

The reticulation-number formula is the cycle rank $|E|+|A|-|V|+1$ of the underlying graph, adjusted by the extra roots.

## Sources

- N. Holtgrefe, K. T. Huber, L. van Iersel, M. Jones, "Characterizing semi-directed phylogenetic networks and their multi-rootable variants", *Theory in Biosciences* 145(1) (2025), 4, Theorem 3, <https://doi.org/10.1007/s12064-025-00453-8> (preprint arXiv:2507.18772).
