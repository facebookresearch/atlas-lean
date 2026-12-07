# Regular means least-resolved with PCC

This page compares regular networks with least-resolved networks. Regular networks match the Hasse diagram of their clusters through the map $v\mapsto C(v)$. Least-resolved networks cannot be simplified by shortcut deletions and arc contractions without losing their clusters. The question is how the two notions relate under path-cluster comparability.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$, and $\mathscr{C}_N=\{C(v): v\in V(N)\}$ is the set of (hardwired) clusters. In the *ancestor order* of $N$, $u\preceq_N v$ holds when there is a directed path from $v$ to $u$.

**Definitions.**

- The *Hasse diagram* $\mathscr{H}[\mathscr{C}_N]$ of $(\mathscr{C}_N,\subseteq)$ has the clusters of $N$ as its vertices. It has an arc from $C$ to $C'$ when $C'\subsetneq C$ and no cluster $C''$ of $N$ satisfies $C'\subsetneq C''\subsetneq C$ (arcs from a cluster to the clusters it covers).
- $N$ is *regular* if the map $v\mapsto C(v)$ is an isomorphism from $N$ onto the Hasse diagram $\mathscr{H}[\mathscr{C}_N]$.
- $N$ satisfies *path-cluster comparability* (PCC) if, for all vertices $u,v$, $u$ and $v$ are comparable in the ancestor order of $N$ exactly when $C(u)\subseteq C(v)$ or $C(v)\subseteq C(u)$.
- A *shortcut* is an arc $(u,w)$ together with a longer directed $u$-$w$ path. *Deleting a shortcut* removes the arc $(u,w)$. *Contracting an arc* $(u,w)$ removes it and merges $u$ and $w$ into one vertex, which keeps all other arcs of $u$ and $w$.
- $N$ is *least-resolved* if no network $N'$ with $\mathscr{C}_{N'}=\mathscr{C}_N$ is obtained from $N$ by a nonempty sequence of shortcut deletions and arc contractions.

**Theorem.** A network is regular if and only if it is least-resolved and satisfies (PCC).

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: corollary on regular and least-resolved networks (cor:regular-IFF-least-resolved).
