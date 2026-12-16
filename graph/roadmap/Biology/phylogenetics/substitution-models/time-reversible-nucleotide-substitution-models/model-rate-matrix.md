# Tree-induced rates: the rate matrix of the model

Let $H$ be the hierarchy of a rooted tree
whose leaves are the states $X$, with rates $\omega$ at its vertices. The rate matrix $Q$ of the
model has entry $Q_{xy} = \omega(\mathrm{mrca}(x, y))$, the rate at the most recent common ancestor
of $x$ and $y$, for states $x \ne y$, and each diagonal entry is minus the sum of the other entries
of its row.

## Sources

- M. Hendriksen and J. A. Shore, "Phylosymmetric algebras: mathematical properties of a new tool in phylogenetics", Bulletin of Mathematical Biology 82 (2020), 151, https://doi.org/10.1007/s11538-020-00832-w; numbering of arXiv:2009.11599v1 (2020) (the version read): the rate of change between two states is the rate at their most recent common ancestor (Abstract and Section 1), and the diagonal entries are chosen to give zero row sums (Section 2, Example 1).
