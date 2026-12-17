# Tree-child networks

Let $X$ be a non-empty finite set of taxa. If $|X| = 1$, the only **rooted binary phylogenetic network** on $X$ is the single vertex labelled by the element of $X$, which is both root and leaf. If $|X| \ge 2$, a **rooted binary phylogenetic network** on $X$ is a directed acyclic graph $G$ on a finite vertex set $V$, without parallel arcs, with a root from which every vertex is reached by a directed path, such that the root has in-degree $0$ and out-degree $2$; the vertices of out-degree $0$ (the leaves) have in-degree $1$ and are exactly the images of an injective labelling $\mathrm{leaf} : X \to V$; every other vertex is either a *tree vertex* (in-degree $1$, out-degree $2$) or a *reticulation* (in-degree $2$, out-degree $1$). A vertex $v$ is *visible* if some leaf $x$ has the property that every directed path from the root to $x$ passes through $v$.

**Definition.** $G$ is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf.

**Proposition.** For a rooted binary phylogenetic network $G$ the following are equivalent:

1. $G$ is tree-child;
2. (*tree-path property*) every vertex $v$ has a directed path to a leaf on which every vertex other than $v$ and the leaf is a tree vertex;
3. no tree vertex has two reticulation children and no reticulation has a reticulation child.

Moreover, every vertex of a tree-child network is visible.

## Sources

- S. Kong, J. C. Pons, L. Kubatko and K. Wicke, "Classes of explicit phylogenetic networks and their biological and mathematical significance", Journal of Mathematical Biology 84 (2022), 47, <https://doi.org/10.1007/s00285-022-01746-y>. Definition 1 (Section 2) and Section 3.1, "Tree-child networks".
- G. Cardona, F. Rosselló and G. Valiente, "Comparison of tree-child phylogenetic networks", IEEE/ACM Transactions on Computational Biology and Bioinformatics 6 (2009), 552–569, <https://doi.org/10.1109/TCBB.2007.70270>.
