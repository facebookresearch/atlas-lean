# Shared vertex of the flower associahedra

This page asks where the associahedra of the flower, a family grown around one permutohedron, meet inside the link $\mathcal T_n$ of Billera–Holmes–Vogtmann tree space.

Let $\mathrm{BHV}_n$ be the Billera–Holmes–Vogtmann space of phylogenetic trees with leaves labelled $0, 1, \dots, n$ and nonnegative interior edge lengths (every interior vertex has degree at least three); it is a cone over the subspace $\mathcal T_n$ of trees whose interior edge lengths sum to $1$. $\mathcal T_n$ is a pure simplicial complex of dimension $n-3$ with one $(k-1)$-simplex for each tree with $k$ interior edges and $(2n-3)!! = 1 \cdot 3 \cdots (2n-3)$ maximal simplices (chambers), two chambers being adjacent when their trees differ by a single rotation (nearest-neighbour interchange). A rotation collapses one interior edge of a binary tree and expands the resulting degree-four vertex into a different binary tree. So a vertex of $\mathcal T_n$ is given by a tree with one interior edge.

Let $K_n$ be the $(n-2)$-dimensional associahedron, the simple convex polytope whose faces correspond to the bracketings of $n$ letters. Its boundary complex, dualized, is the dual associahedron $K_n$. This is a simplicial $(n-3)$-sphere whose $k$-simplices correspond to planar rooted trees with $n$ leaves labelled in a fixed order and $k+1$ interior edges. Rooting at leaf $0$, labelling the other $n$ leaves in a chosen planar order and forgetting planarity embeds it in $\mathcal T_n$ as a subcomplex.

A caterpillar is a tree that becomes a path when all its leaves are deleted. Let $P_{n-1}$ be the $(n-2)$-dimensional permutohedron, the simple convex polytope whose faces correspond to the ordered partitions of a set of $n-1$ letters. Its boundary complex, dualized, is the dual permutohedron $P_{n-1}$. This is a simplicial $(n-3)$-sphere whose $k$-simplices correspond to caterpillars with $n+1$ labelled leaves, two labels fixed at the two ends, and $k+1$ interior edges. It embeds in $\mathcal T_n$ as a subcomplex.

Fix the permutohedron $P_{n-1}$ of caterpillars with leaves $0$ and $n$ at the two ends; each of its $(n-1)!$ chambers, a caterpillar whose leaves read $0,a_1,\dots,a_{n-1},n$ along it, lies in a distinct associahedron $K_n$, the one for the cyclic order $(0,a_1,\dots,a_{n-1},n)$ (rooting at leaf $0$). This collection of $(n-1)!$ associahedra is the [**flower**](the-flower-covers-the-tree-space-link.md).

**Corollary.** As embedded in $\mathcal T_n$, all the associahedra of the flower share the vertex of $\mathcal T_n$ given by the tree with one interior edge separating $\{0,n\}$ from $\{1,\dots,n-1\}$.

## Depends on

- [The flower covers the tree-space link](the-flower-covers-the-tree-space-link.md)

## Proof depends on

- [The flower covers the tree-space link](the-flower-covers-the-tree-space-link.md)

## Sources

- Satyan L. Devadoss, Daoji Huang, Dominic Spadacene, "Polyhedral Covers of Tree Space", arXiv (2013). Section 1 (definition of $\mathcal T_n$), the definition of the flower before Theorem 3, Corollary 5. <https://doi.org/10.48550/arXiv.1311.0766>. Published version: SIAM Journal on Discrete Mathematics 28(3) (2014), 1508–1514, <https://doi.org/10.1137/130947532>; the locator above refers to the arXiv version.
