# Expected long-run type proportions

This page concerns the discrete-time binary tree with mutation and reversion. The root has a given type. The question is the expected share of a given nonzero type among all nonzero-type nodes, given that the tree splits at least once. This share is a function of the branching probability.

**Model.** Every node of a random binary tree carries a type $j \in \{0,1,2,\dots\}$ (the number of accumulated mutations). In discrete time a node has no offspring with probability $q$ and two offspring with probability $p = 1 - q$. The two offspring of a type-$j$ node have types $0$ (wild type or revertant) and $j+1$ (one more mutation). Let $S$ be the number of non-root nodes with nonzero type (equivalently the number of splits). Let $X^{(k)}$ be the number of non-root nodes of type $k \ge 1$. Let $\mathbb{P}_j$ be the law started from a root of type $j \ge 0$, and let $\mathbb{E}_j$ be the expectation under $\mathbb{P}_j$. The indicator $\mathbf{1}\{A\}$ equals $1$ when condition $A$ holds and $0$ otherwise.

**Theorem.** *(Long-run proportions.)* For $0<p<1/2$, with the incomplete beta function $B(z; a, b) = \int_0^z u^{a-1}(1-u)^{b-1}du$,

$$\mathbb{E}_j\left[\frac{X^{(k)}}{S}\,\Big|\, S \ge 1\right] = \frac{q}{p}B(p; k+1, -1) + \frac{q}{p}\,\mathbf{1}\{k > j\}\Big((k+1-j)\,B(p; k - j, 0) - \frac{p^{k-j}}{q}\Big).$$

## Sources

- Q. Huang and N. Privault, "Binary Galton–Watson trees with mutations", *Communications in Nonlinear Science and Numerical Simulation* 156 (2026), 109623, Corollary 2.4, <https://doi.org/10.1016/j.cnsns.2025.109623> (preprint arXiv:2501.10951).
