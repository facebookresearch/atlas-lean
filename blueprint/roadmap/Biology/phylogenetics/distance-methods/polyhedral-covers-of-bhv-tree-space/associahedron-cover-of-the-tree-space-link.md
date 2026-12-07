# Associahedron cover of the tree-space link

This page counts the copies of the associahedron inside the link $\mathcal T_n$ of Billera–Holmes–Vogtmann tree space. It asks how many embeddings of the dual associahedron there are, whether together they cover $\mathcal T_n$, and how many of them contain a given chamber.

Let $\mathrm{BHV}_n$ be the Billera–Holmes–Vogtmann space of phylogenetic trees with leaves labelled $0, 1, \dots, n$ and nonnegative interior edge lengths (every interior vertex has degree at least three); it is a cone over the subspace $\mathcal T_n$ of trees whose interior edge lengths sum to $1$. $\mathcal T_n$ is a pure simplicial complex of dimension $n-3$ with one $(k-1)$-simplex for each tree with $k$ interior edges and $(2n-3)!! = 1 \cdot 3 \cdots (2n-3)$ maximal simplices (chambers), two chambers being adjacent when their trees differ by a single rotation (nearest-neighbour interchange). A rotation collapses one interior edge of a binary tree and expands the resulting degree-four vertex into a different binary tree.

Let $K_n$ be the $(n-2)$-dimensional associahedron, the simple convex polytope whose faces correspond to the bracketings of $n$ letters. Its boundary complex, dualized, is the dual associahedron $K_n$. This is a simplicial $(n-3)$-sphere whose $k$-simplices correspond to planar rooted trees with $n$ leaves labelled in a fixed order and $k+1$ interior edges. Its chambers are planar binary trees, adjacent when they differ by a rotation. Rooting at leaf $0$, labelling the other $n$ leaves $1, \dots, n$ in a chosen planar order and then forgetting planarity embeds the dual associahedron $K_n$ in $\mathcal T_n$ as a subcomplex. The symmetric group on the labels is the group of permutations of $1, \dots, n$. A collection of subcomplexes covers $\mathcal T_n$ when their union is $\mathcal T_n$.

**Proposition.** There are $n!/2$ distinct embeddings of the dual associahedron $K_n$ in $\mathcal T_n$, permuted by the symmetric group on the labels; together they cover $\mathcal T_n$, and each chamber lies in exactly $2^{n-2}$ of them.

## Expansion

The dual associahedron $K_n$ parameterizes planar rooted trees with $n$ labelled leaves in a fixed order, adjacent chambers differing by a rotation. Rooting at leaf $0$, the planar orders of the remaining $n$ leaves give $n!$ labelings, identified in pairs by reversal, hence $n!/2$ embeddings; a binary tree admits $2^{n-2}$ planar embeddings up to reversal (one flip per internal vertex below the root), giving the multiplicity.

## Sources

- Satyan L. Devadoss, Daoji Huang, Dominic Spadacene, "Polyhedral Covers of Tree Space", arXiv (2013). Proposition 1. <https://doi.org/10.48550/arXiv.1311.0766>. Published version: SIAM Journal on Discrete Mathematics 28(3) (2014), 1508–1514, <https://doi.org/10.1137/130947532>; the locator above refers to the arXiv version.
