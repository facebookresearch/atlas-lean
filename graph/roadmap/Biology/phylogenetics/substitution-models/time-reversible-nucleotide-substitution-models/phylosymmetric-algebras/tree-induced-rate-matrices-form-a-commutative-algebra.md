# Tree-induced rate matrices form a commutative algebra

**Construction.** Let $\mathcal T$ be a rooted tree whose $n$ leaves are the character states (e.g. amino acids), given by its clusters, the sets of leaves below its vertices, and assign a rate $\omega(u)$ to each non-leaf vertex $u$, with different rates at different non-leaf vertices. The rate of change between states $x\ne y$ in the [rate matrix of the model](../model-rate-matrix.md) is the rate at their [most recent common ancestor](../mrca.md), $\omega(\mathrm{mrca}(x,y))$. For a rate value $\alpha$, the [**$\alpha$-mrca graph**](../rate-graph.md) $G_\alpha$ has an edge $\{x,y\}$ iff $x\ne y$ and $\omega(\mathrm{mrca}(x,y))=\alpha$. Set

$$Q_\alpha=-L(G_\alpha)=A(G_\alpha)-D(G_\alpha),$$

[minus the graph Laplacian](../rate-matrix.md). The [**phylosymmetric algebra**](../phylosymmetric-algebra.md) is $\mathcal Q_{\mathcal T}=\operatorname{span}_{\mathbb R}\{Q_\alpha\}$, over the rates $\alpha$ of the non-leaf vertices.

**Theorem.** $\mathcal Q_{\mathcal T}$ is a commutative matrix algebra: for all $A,B\in\mathcal Q_{\mathcal T}$, the product $AB$ lies in $\mathcal Q_{\mathcal T}$ and $AB=BA$. This holds for every rooted tree with distinct rates at its non-leaf vertices, binary or not.

## Remarks

For a non-leaf vertex $u$ with rate $\alpha$, the graph $G_\alpha$ is [complete multipartite on the leaves below $u$](../rate-graph-adj-iff-mem-children.md), with one part per child of $u$, plus isolated vertices.

## Sources

- Michael Hendriksen, Julia A. Shore, "Phylosymmetric algebras: mathematical properties of a new tool in phylogenetics", arXiv:2009.11599 (2020), Theorems 1, 2 and 5–11, <https://doi.org/10.48550/arXiv.2009.11599>.
