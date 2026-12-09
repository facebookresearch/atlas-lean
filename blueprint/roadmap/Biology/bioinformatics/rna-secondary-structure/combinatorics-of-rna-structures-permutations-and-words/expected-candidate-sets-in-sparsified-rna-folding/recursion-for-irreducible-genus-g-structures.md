# Recursion for irreducible genus-g structures

This page relates the generating function of irreducible RNA structures of fixed topological genus to the generating functions of all structures of each genus. Counting these irreducible structures is the combinatorial input for counting candidates of the interval-splitting rule in sparsified RNA folding.

**Setting.** Let $\mathbf{d}_g(n)$ count genus-$g$ RNA structures (diagrams over one backbone with $n$ vertices, in which each vertex lies in at most one arc and every arc $(i,j)$ has length $j - i \ge 2$, whose fatgraph has topological genus $g$) and $\mathbf{d}^*_g(n)$ the irreducible ones (those that cannot be cut between two vertices without cutting an arc), with generating functions $\mathbf{D}_g(z) = \sum_{n \ge 0}\mathbf{d}_g(n)z^n$ and $\mathbf{D}^*_g(z) = \sum_{n \ge 0}\mathbf{d}^*_g(n)z^n$.

**Lemma.** $\mathbf{D}_0^* = 1 - 1/\mathbf{D}_0$ and, for $g \ge 1$, $\mathbf{D}^*_g = -\big[(\mathbf{D}^*_0 - 1)\mathbf{D}_g + \sum_{g_1=1}^{g-1}\mathbf{D}^*_{g_1}\mathbf{D}_{g-g_1}\big]/\mathbf{D}_0$.

## Expansion

Every structure factors uniquely as a sequence of irreducible blocks, so $\mathbf{D}_0 = 1/(1 - \mathbf{D}^*_0)$, and at higher genus the total genus distributes over the blocks, giving the convolution recursion.

## Sources

- Fenix WD Huang, Christian M Reidys, "On the combinatorics of sparsification", Algorithms for Molecular Biology 7 (2012), 28, <https://doi.org/10.1186/1748-7188-7-28>. Published version of arXiv:1201.0308, cited next; locators there refer to the arXiv version.
- Fenix W. D. Huang, Christian M. Reidys, "On the combinatorics of sparsification", arXiv (2011). Lemma 2. <https://doi.org/10.48550/arXiv.1201.0308>
