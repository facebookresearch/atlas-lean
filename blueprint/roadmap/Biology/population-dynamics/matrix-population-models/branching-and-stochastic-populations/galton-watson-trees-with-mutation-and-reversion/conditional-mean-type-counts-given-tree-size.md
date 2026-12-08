# Conditional mean type counts given tree size

This page concerns the discrete-time binary tree with mutation and reversion. The root has a given type. The question is the expected number of nodes of a given nonzero type when the number of splits of the tree is fixed.

**Model.** Every node of a random binary tree carries a type $j \in \{0,1,2,\dots\}$ (the number of accumulated mutations). In discrete time a node has no offspring with probability $q$ and two offspring with probability $p = 1 - q$. The two offspring of a type-$j$ node have types $0$ (wild type or revertant) and $j+1$ (one more mutation). Let $S$ be the number of non-root nodes with nonzero type (equivalently the number of splits). Let $X^{(l)}$ be the number of non-root nodes of type $l \ge 1$, and let $C_m = \frac{1}{m+1}\binom{2m}{m}$ be the Catalan numbers. Let $\mathbb{P}_j$ be the law started from a root of type $j \ge 0$, and let $\mathbb{E}_j$ be the expectation under $\mathbb{P}_j$. The indicator $\mathbf{1}\{A\}$ equals $1$ when condition $A$ holds and $0$ otherwise.

**Theorem.** For $l, m \ge 1$,

$$\mathbb{E}_j\big[X^{(l)} \mid S = m\big] = \frac{1}{C_m}\left(\mathbf{1}\{0 < l - j \le m\}\,\frac{l - j + 1}{m+1}\binom{2m - l + j}{m} + \mathbf{1}\{m \ge l\}\binom{2m - l}{m+1}\right).$$

## Expansion

Given the shape, types are deterministic, so counting type-$l$ nodes reduces to counting binary trees with marked right paths of length $l$, giving ballot-type binomial expressions.

## Sources

- Q. Huang and N. Privault, "Binary Galton–Watson trees with mutations", *Communications in Nonlinear Science and Numerical Simulation* 156 (2026), 109623, Corollary 2.3, <https://doi.org/10.1016/j.cnsns.2025.109623> (preprint arXiv:2501.10951).
