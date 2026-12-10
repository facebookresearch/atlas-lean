# Split count law of discrete-time mutation trees

This page concerns a random binary tree in discrete time whose nodes carry mutation counts as types. It asks how the number of splits is distributed, when this number is finite, and what its mean is. This number equals the number of non-root nodes of nonzero type.

**Model.** Every node of a random binary tree carries a type $j \in \{0,1,2,\dots\}$ (the number of accumulated mutations). In discrete time a node has no offspring with probability $q$ and two offspring with probability $p = 1 - q$. The two offspring of a type-$j$ node have types $0$ (wild type or revertant) and $j+1$ (one more mutation). Let $S$ be the number of non-root nodes with nonzero type (equivalently the number of splits; the total progeny is $1 + 2S$). Let $C_n = \frac{1}{n+1}\binom{2n}{n}$ be the Catalan numbers, let $\mathbb{E}$ denote expectation, and let $\delta$ be the variable of the probability generating function $\mathbb{E}[\delta^S]$ of $S$.

**Proposition.** *(Discrete time.)* $\mathbb{P}(S = n) = q\,(pq)^n C_n$ for $n \ge 0$, with $\mathbb{E}[\delta^S] = \dfrac{1 - \sqrt{1 - 4pq\delta}}{2p\delta}$; $S < \infty$ a.s. iff $p \le 1/2$, and then (for $p < 1/2$) $\mathbb{E}S = p/(q - p)$.

## Expansion

Since every split creates exactly one nonzero-type child, $S$ is the number of internal nodes of a binary Galton–Watson tree, whose law is $q(pq)^nC_n$ by counting binary trees with $n$ internal nodes; the generating function solves $G = q + p\delta G^2$.

## Sources

- Q. Huang and N. Privault, "Binary Galton–Watson trees with mutations", *Communications in Nonlinear Science and Numerical Simulation* 156 (2026), 109623, Proposition 2.1 and the mean formula stated right after it, <https://doi.org/10.1016/j.cnsns.2025.109623> (preprint arXiv:2501.10951).
