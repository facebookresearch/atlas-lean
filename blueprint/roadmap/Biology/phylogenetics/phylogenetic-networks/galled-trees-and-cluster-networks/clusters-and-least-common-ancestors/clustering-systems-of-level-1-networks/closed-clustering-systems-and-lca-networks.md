# Closed clustering systems and lca-networks

This page asks which clustering systems come from networks in which every nonempty set of taxa has a unique least common ancestor. It also asks whether the regular network and the cluster network of such a clustering system have this property.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$, and $\mathscr{C}_N=\{C(v): v\in V(N)\}$ is the set of (hardwired) clusters. A *clustering system* on $X$ is a family $\mathscr{C}\subseteq 2^X$ with $\emptyset\notin\mathscr{C}$, $X\in\mathscr{C}$ and $\{x\}\in\mathscr{C}$ for all $x\in X$; every $\mathscr{C}_N$ is one. In the *ancestor order* of $N$, $u\preceq_N v$ holds when there is a directed path from $v$ to $u$. A *hybrid vertex* has in-degree at least $2$, and a *tree vertex* has in-degree at most $1$.

**Definitions.**

- A *least common ancestor* of a nonempty $A\subseteq X$ is a vertex $v$ with $A\subseteq C(v)$ such that no vertex $u\neq v$ with $u\preceq_N v$ satisfies $A\subseteq C(u)$.
- $N$ satisfies *path-cluster comparability* (PCC) if, for all vertices $u,v$, $u$ and $v$ are comparable in the ancestor order of $N$ exactly when $C(u)\subseteq C(v)$ or $C(v)\subseteq C(u)$.
- $N$ is *regular* if the map $v\mapsto C(v)$ is an isomorphism from $N$ onto the Hasse diagram $\mathscr{H}[\mathscr{C}_N]$ of $(\mathscr{C}_N,\subseteq)$ (arcs from a cluster to the clusters it covers). The *regular network* of $\mathscr{C}$ is the regular network $N$ with $\mathscr{C}_N=\mathscr{C}$, see [Unique regular network of a clustering system](unique-regular-network-of-a-clustering-system.md).
- $N$ is a *cluster network* if it satisfies (PCC), distinct vertices share a cluster only when one is a hybrid vertex and the other its child, no cluster lies strictly between the clusters of a parent and its child, and every hybrid vertex has exactly one child, which is a tree vertex. The *cluster network* of $\mathscr{C}$ is the cluster network $N$ with $\mathscr{C}_N=\mathscr{C}$, see [Unique cluster network of a clustering system](unique-cluster-network-of-a-clustering-system.md).

**Proposition.** A clustering system is *closed* (nonempty intersections of clusters are clusters) if and only if it is the clustering system of an *lca-network*, i.e. one in which every nonempty $A\subseteq X$ has a unique least common ancestor. In that case both the regular and the cluster network of $\mathscr{C}$ are lca-networks.

## Expansion

In a network satisfying (PCC) the lca of a set $A$ is unique exactly when the clusters containing $A$ have a unique minimal element, which is the closure property.

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: Theorem on (PCC) lca-networks and closedness (thm:PCC::lca<->closed), Proposition 6.21.
