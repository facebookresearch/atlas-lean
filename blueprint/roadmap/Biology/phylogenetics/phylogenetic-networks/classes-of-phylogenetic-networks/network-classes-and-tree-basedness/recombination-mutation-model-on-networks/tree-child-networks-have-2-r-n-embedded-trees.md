# Tree-child networks have $2^{r(N)}$ embedded trees

This page asks how many distinct embedded spanning trees a tree-child phylogenetic network has. These are the unrooted trees that arise when one incoming arc is kept at each reticulation.

**Setting.** Let $N$ be a rooted binary phylogenetic network on a finite set $X$. It is a directed acyclic graph with one root of in-degree zero and leaves (out-degree zero, in-degree one) labelled by $X$. Every other vertex is either a tree vertex (in-degree one, out-degree two) or a reticulation (in-degree two, out-degree one). Write $r(N)$ for its number of reticulations. Deleting one of the two incoming arcs at every reticulation gives a rooted tree $T_R$, one for each of the $2^{r(N)}$ choices $R$. Forgetting directions, the **embedded spanning trees** $S(N)$ are these trees up to isomorphisms fixing $X$. Thus $1 \le |S(N)| \le 2^{r(N)}$, where $|S(N)|$ is the number of elements of $S(N)$. $N$ is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf.

**Theorem.** If $N$ is tree-child, then $|S(N)| = 2^{r(N)}$.

## Expansion

Tree-child networks have a cherry or a reticulated cherry, and reducing one keeps the network tree-child. Induction on this reduction shows that the $2^{r(N)}$ arc choices give pairwise non-isomorphic spanning trees.

## Sources

- Andrew Francis and Vincent Moulton, "Identifiability of tree-child phylogenetic networks under a probabilistic recombination-mutation model of evolution", arXiv:1712.04223 (2017), Theorem 3.3, <https://doi.org/10.48550/arXiv.1712.04223>. Published version: Journal of Theoretical Biology, Volume 446, 7 June 2018, Pages 160-167, <https://doi.org/10.1016/j.jtbi.2018.03.011>.
