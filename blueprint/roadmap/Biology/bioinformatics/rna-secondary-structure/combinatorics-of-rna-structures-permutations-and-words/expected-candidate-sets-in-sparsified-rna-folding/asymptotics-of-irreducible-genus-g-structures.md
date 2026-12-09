# Asymptotics of irreducible genus-g structures

This page asks how many irreducible RNA structures of a fixed positive topological genus exist over $n$ vertices, compared with all structures of that genus. The comparison controls the size of the candidate set in sparsified RNA folding.

**Setting.** Let $\mathbf{d}_g(n)$ count genus-$g$ RNA structures (diagrams over one backbone with $n$ vertices, in which each vertex lies in at most one arc and every arc $(i,j)$ has length $j - i \ge 2$, whose fatgraph has topological genus $g$) and $\mathbf{d}^*_g(n)$ the irreducible ones (those that cannot be cut between two vertices without cutting an arc), with generating functions $\mathbf{D}_g(z) = \sum_{n \ge 0}\mathbf{d}_g(n)z^n$ and $\mathbf{D}^*_g(z) = \sum_{n \ge 0}\mathbf{d}^*_g(n)z^n$. A power series is algebraic if it satisfies a nonzero polynomial equation with coefficients polynomial in $z$.

**Theorem.** Consider the generating functions $\mathbf{D}^*_g$ of irreducible genus-$g$ structures. For $g \ge 1$ these are algebraic with $\mathbf{d}^*_g(n) \sim k_g\, n^{3(g - 1/2)}\gamma^n$, $\gamma \approx 2.618$, the same exponential growth and polynomial exponent as $\mathbf{d}_g(n)$. Here $k_g > 0$ is a constant depending only on $g$, and $\gamma$ is the exponential growth rate.

## Sources

- Fenix WD Huang, Christian M Reidys, "On the combinatorics of sparsification", Algorithms for Molecular Biology 7 (2012), 28, <https://doi.org/10.1186/1748-7188-7-28>. Published version of arXiv:1201.0308, cited next; locators there refer to the arXiv version.
- Fenix W. D. Huang, Christian M. Reidys, "On the combinatorics of sparsification", arXiv (2011). Theorem 2. <https://doi.org/10.48550/arXiv.1201.0308>
