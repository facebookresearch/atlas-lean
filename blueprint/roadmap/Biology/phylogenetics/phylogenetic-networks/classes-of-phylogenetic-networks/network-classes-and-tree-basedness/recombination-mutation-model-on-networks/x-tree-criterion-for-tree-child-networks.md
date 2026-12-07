# X-tree criterion for tree-child networks

This page describes the tree-child phylogenetic networks whose embedded spanning trees are all X-trees. The recombination–mutation model needs this condition, and the page gives it in terms of the arcs that leave the root.

**Setting.** Let $N$ be a rooted binary phylogenetic network on a finite set $X$. It is a directed acyclic graph with one root $\rho$ of in-degree zero and leaves (out-degree zero, in-degree one) labelled by $X$. Every other vertex is either a tree vertex (in-degree one, out-degree two) or a reticulation (in-degree two, out-degree one). Deleting one of the two incoming arcs at every reticulation gives a rooted tree $T_R$, one for each choice $R$. Forgetting directions, the **embedded spanning trees** $S(N)$ are these trees up to isomorphisms fixing $X$. An **$X$-tree** is an unrooted tree with leaf set exactly $X$ whose internal vertices have degree $2$ or $3$. $N$ is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf.

**Lemma.** Let $N$ be a tree-child network on $X$. Every element of $S(N)$ is an $X$-tree if and only if no arc joins the root to a reticulation.

## Sources

- Andrew Francis and Vincent Moulton, "Identifiability of tree-child phylogenetic networks under a probabilistic recombination-mutation model of evolution", arXiv:1712.04223 (2017), Lemma 3.1, <https://doi.org/10.48550/arXiv.1712.04223>. Published version: Journal of Theoretical Biology, Volume 446, 7 June 2018, Pages 160-167, <https://doi.org/10.1016/j.jtbi.2018.03.011>.
