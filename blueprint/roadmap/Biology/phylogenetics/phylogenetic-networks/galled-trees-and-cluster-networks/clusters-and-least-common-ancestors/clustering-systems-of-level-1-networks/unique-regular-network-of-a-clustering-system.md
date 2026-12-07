# Unique regular network of a clustering system

This page asks which network realizes a given clustering system in the most rigid way. In such a network the vertices correspond one-to-one to the clusters, and the arcs follow cluster inclusion. The page asks whether such a network exists and whether it is unique.

**Setting.** A *network* $N$ on a finite taxon set $X$ is a rooted directed acyclic graph whose leaf set is $X$. For a vertex $v$, its *cluster* $C(v)\subseteq X$ is the set of leaves reachable from $v$, and $\mathscr{C}_N=\{C(v): v\in V(N)\}$ is the set of (hardwired) clusters. A *clustering system* on $X$ is a family $\mathscr{C}\subseteq 2^X$ with $\emptyset\notin\mathscr{C}$, $X\in\mathscr{C}$ and $\{x\}\in\mathscr{C}$ for all $x\in X$; every $\mathscr{C}_N$ is one.

**Definitions.**

- The *Hasse diagram* $\mathscr{H}[\mathscr{C}]$ of $(\mathscr{C},\subseteq)$ has the clusters of $\mathscr{C}$ as its vertices. It has an arc from $C$ to $C'$ when $C'\subsetneq C$ and no $C''\in\mathscr{C}$ satisfies $C'\subsetneq C''\subsetneq C$ (arcs from a cluster to the clusters it covers).
- $N$ is *regular* if the map $v\mapsto C(v)$ is an isomorphism from $N$ onto the Hasse diagram $\mathscr{H}[\mathscr{C}_N]$ of $(\mathscr{C}_N,\subseteq)$.

**Proposition.** For every clustering system $\mathscr{C}$ there is a unique regular network $N$ with $\mathscr{C}_N=\mathscr{C}$, namely $\mathscr{H}[\mathscr{C}]$.

## Expansion

The Hasse diagram of $\mathscr{C}$ is rooted at $X$ and has the singletons as its leaves, and the cluster of the vertex $C$ is $C$ itself, so it is a regular network for $\mathscr{C}$; any regular network is isomorphic to it by definition, giving uniqueness.

## Sources

- Marc Hellmuth, David Schaller and Peter F. Stadler, "Clustering systems of phylogenetic networks", Theory in Biosciences 142 (2023), 301–358, <https://doi.org/10.1007/s12064-023-00398-w>; numbering as in arXiv:2204.13466: Proposition 3.42.
