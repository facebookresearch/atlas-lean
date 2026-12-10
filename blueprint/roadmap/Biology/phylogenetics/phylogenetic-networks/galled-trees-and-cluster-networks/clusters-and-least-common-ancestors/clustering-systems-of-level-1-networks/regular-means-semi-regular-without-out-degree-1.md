# Regular means semi-regular without out-degree 1

This page compares regular networks with semi-regular networks. Regular networks match the Hasse diagram of their clusters through the map $v\mapsto C(v)$. Semi-regular networks have path-cluster comparability and no shortcuts. The question is what a semi-regular network needs in addition to be regular.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$, and $\mathscr{C}_N=\{C(v): v\in V(N)\}$ is the set of (hardwired) clusters. In the *ancestor order* of $N$, $u\preceq_N v$ holds when there is a directed path from $v$ to $u$. The *out-degree* of a vertex is the number of arcs that leave it.

**Definitions.**

- The *Hasse diagram* $\mathscr{H}[\mathscr{C}_N]$ of $(\mathscr{C}_N,\subseteq)$ has the clusters of $N$ as its vertices. It has an arc from $C$ to $C'$ when $C'\subsetneq C$ and no cluster $C''$ of $N$ satisfies $C'\subsetneq C''\subsetneq C$ (arcs from a cluster to the clusters it covers).
- $N$ is *regular* if the map $v\mapsto C(v)$ is an isomorphism from $N$ onto the Hasse diagram $\mathscr{H}[\mathscr{C}_N]$.
- $N$ satisfies *path-cluster comparability* (PCC) if, for all vertices $u,v$, $u$ and $v$ are comparable in the ancestor order of $N$ exactly when $C(u)\subseteq C(v)$ or $C(v)\subseteq C(u)$.
- $N$ is *semi-regular* if it satisfies (PCC) and has no shortcut (an arc $(u,w)$ together with a longer directed $u$-$w$ path).

**Theorem.** A network is regular if and only if it is semi-regular and has no vertex of out-degree $1$.

## Expansion

A semi-regular network differs from a regular one only by chains of vertices with the same cluster, which are exactly the out-degree-$1$ vertices; forbidding them recovers the Hasse diagram.

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: Theorem 4.8.
