# LSA structure of the root biconnected component

This page looks at a binary phylogenetic network whose root lies inside a non-trivial biconnected component. It asks where the lowest stable ancestors of the lowest vertices of that component can lie.

**Setting.** A phylogenetic network $N$ on a finite set $X$ is a rooted acyclic digraph with leaves bijectively labelled by $X$ and no vertex of in- and out-degree $1$. Its root $\rho$ is its unique vertex of in-degree $0$. An interior vertex is a *tree vertex* if it has in-degree $1$, and a *reticulation* if its in-degree is greater than $1$. $N$ is *binary* if the root and tree vertices have out-degree $2$ and reticulations have in-degree $2$ and out-degree $1$. A vertex $v$ is *below* $u$ if there is a directed path from $u$ to $v$. A vertex of a set $U$ is *lowest* in $U$ if no vertex of $U$ is below it. A *biconnected component* of $N$ is a maximal subgraph without a cut vertex, that is, without a vertex whose removal disconnects the underlying undirected graph. It is *non-trivial* if it contains more than one arc. A *stable ancestor* of $U \subseteq V(N)$ is a vertex outside $U$ lying on every root-to-$U$ path. The lowest one is $\mathrm{LSA}(U)$, and $\mathrm{LSA}(v)$ means $\mathrm{LSA}(\{v\})$.

**Theorem.** If the root of a binary network lies in a non-trivial biconnected component $H$, then $H$ has a lowest vertex $v$ with $\mathrm{LSA}(v) = \rho$.

## Expansion

The proof picks, among reticulations of $H$ whose lowest stable ancestor is closest to the root, one that is lowest. It then minimizes the number of alternating vertices on undirected paths that avoid a given arc, and shows that any counterexample would produce a reticulation with a higher lowest stable ancestor.

## Sources

- L. van Iersel, V. Moulton, E. de Swart, T. Wu, "Binets: fundamental building blocks for phylogenetic networks", Bulletin of Mathematical Biology 79(5) (2017) 1135–1154, Theorem 1, <https://doi.org/10.1007/s11538-017-0275-4>, PMCID PMC5488434.
