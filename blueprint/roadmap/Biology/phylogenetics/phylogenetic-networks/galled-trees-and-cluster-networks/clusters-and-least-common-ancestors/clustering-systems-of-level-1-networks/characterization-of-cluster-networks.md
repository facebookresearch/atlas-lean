# Characterization of cluster networks

Cluster networks are defined by four conditions on clusters and hybrid vertices. The cluster-popping construction produces them. This page relates cluster networks to semi-regularity, to separation of hybrid vertices, and to the phylogenetic condition.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$. In the *ancestor order* of $N$, $u\preceq_N v$ holds when there is a directed path from $v$ to $u$. The *in-degree* and *out-degree* of a vertex are the numbers of arcs that enter and leave it. A *hybrid vertex* has in-degree at least $2$, and a *tree vertex* has in-degree at most $1$. If $(v,u)$ is an arc, then $v$ is a *parent* of $u$ and $u$ is a *child* of $v$.

**Definitions.**

- $N$ satisfies *path-cluster comparability* (PCC) if, for all vertices $u,v$, $u$ and $v$ are comparable in the ancestor order of $N$ exactly when $C(u)\subseteq C(v)$ or $C(v)\subseteq C(u)$.
- $N$ is *semi-regular* if it satisfies (PCC) and has no shortcut (an arc $(u,w)$ together with a longer directed $u$-$w$ path).
- $N$ is a *cluster network* if it satisfies (PCC), distinct vertices share a cluster only when one is a hybrid vertex and the other its child, no cluster lies strictly between the clusters of a parent and its child, and every hybrid vertex has exactly one child, which is a tree vertex.

**Theorem.** A network is a cluster network if and only if it is semi-regular, *separated* (every hybrid vertex has out-degree $1$ and its child is a tree vertex) and phylogenetic (no vertex with out-degree $1$ and in-degree at most $1$; in particular the root does not have out-degree $1$).

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: Definition of cluster networks (Section 4), Theorem 4.17.
