# Permutohedron embeddings in the tree-space link

This page counts the copies of the permutohedron inside the link $\mathcal T_n$ of Billera–Holmes–Vogtmann tree space. It asks how many embeddings of the dual permutohedron there are, and how many of them contain a chamber whose tree is a caterpillar.

Let $\mathrm{BHV}_n$ be the Billera–Holmes–Vogtmann space of phylogenetic trees with leaves labelled $0, 1, \dots, n$ and nonnegative interior edge lengths (every interior vertex has degree at least three); it is a cone over the subspace $\mathcal T_n$ of trees whose interior edge lengths sum to $1$. $\mathcal T_n$ is a pure simplicial complex of dimension $n-3$ with one $(k-1)$-simplex for each tree with $k$ interior edges and $(2n-3)!! = 1 \cdot 3 \cdots (2n-3)$ maximal simplices (chambers), two chambers being adjacent when their trees differ by a single rotation (nearest-neighbour interchange). A rotation collapses one interior edge of a binary tree and expands the resulting degree-four vertex into a different binary tree.

A caterpillar is a tree that becomes a path when all its leaves are deleted. Let $P_{n-1}$ be the $(n-2)$-dimensional permutohedron, the simple convex polytope whose faces correspond to the ordered partitions of a set of $n-1$ letters. Its boundary complex, dualized, is the dual permutohedron $P_{n-1}$. This is a simplicial $(n-3)$-sphere whose $k$-simplices correspond to caterpillar trees with $n+1$ labelled leaves, two chosen labels fixed at the two ends, and $k+1$ interior edges. Its chambers are binary caterpillars, adjacent when they differ by a rotation. Reading its caterpillars as trees of $\mathcal T_n$ embeds the dual permutohedron $P_{n-1}$ in $\mathcal T_n$ as a subcomplex.

**Proposition.** There are $\binom{n+1}{2}$ distinct embeddings of the dual permutohedron $P_{n-1}$ in $\mathcal T_n$, and each chamber corresponding to a caterpillar tree lies in exactly four of them.

## Expansion

The permutohedron arises from caterpillars with fixed end leaves, ordered by the remaining labels; each caterpillar chamber has two leaves at each end, giving four permutohedra through it.

## Sources

- Satyan L. Devadoss, Daoji Huang, Dominic Spadacene, "Polyhedral Covers of Tree Space", arXiv (2013). Proposition 2. <https://doi.org/10.48550/arXiv.1311.0766>. Published version: SIAM Journal on Discrete Mathematics 28(3) (2014), 1508–1514, <https://doi.org/10.1137/130947532>; the locator above refers to the arXiv version.
