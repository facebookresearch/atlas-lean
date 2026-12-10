# Unique cluster network of a clustering system

This page asks whether exactly one cluster network realizes a given clustering system. It also asks how that network is built from the Hasse diagram of the clustering system.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$, and $\mathscr{C}_N=\{C(v): v\in V(N)\}$ is the set of (hardwired) clusters. A *clustering system* on $X$ is a family $\mathscr{C}\subseteq 2^X$ with $\emptyset\notin\mathscr{C}$, $X\in\mathscr{C}$ and $\{x\}\in\mathscr{C}$ for all $x\in X$; every $\mathscr{C}_N$ is one. In the *ancestor order* of $N$, $u\preceq_N v$ holds when there is a directed path from $v$ to $u$. A *hybrid vertex* has in-degree at least $2$, and a *tree vertex* has in-degree at most $1$.

**Definitions.**

- The *Hasse diagram* $\mathscr{H}[\mathscr{C}]$ of $(\mathscr{C},\subseteq)$ has the clusters of $\mathscr{C}$ as its vertices. It has an arc from $C$ to $C'$ when $C'\subsetneq C$ and no $C''\in\mathscr{C}$ satisfies $C'\subsetneq C''\subsetneq C$.
- $N$ satisfies *path-cluster comparability* (PCC) if, for all vertices $u,v$, $u$ and $v$ are comparable in the ancestor order of $N$ exactly when $C(u)\subseteq C(v)$ or $C(v)\subseteq C(u)$.
- $N$ is a *cluster network* if it satisfies (PCC), distinct vertices share a cluster only when one is a hybrid vertex and the other its child, no cluster lies strictly between the clusters of a parent and its child, and every hybrid vertex has exactly one child, which is a tree vertex.

**Theorem.** For every clustering system $\mathscr{C}$ there is a unique cluster network $N$ with $\mathscr{C}_N=\mathscr{C}$. It is obtained from $\mathscr{H}[\mathscr{C}]$ by *expanding* every hybrid vertex $w$: add a new vertex $w'$, redirect all in-arcs of $w$ to $w'$ and add the arc $(w',w)$.

## Expansion

Expanding a hybrid vertex duplicates its cluster on the new in-degree-$\geq 2$, out-degree-$1$ vertex and leaves (PCC) and shortcut-freeness intact, which produces the separated, phylogenetic, semi-regular network, and the [characterization of cluster networks](characterization-of-cluster-networks.md) shows there is only one such network per clustering system.

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: Theorem 4.19.
