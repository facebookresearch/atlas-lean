# Conditional type law is free of p and q

This page concerns the discrete-time binary tree with mutation and reversion. The question is how the counts of each nonzero type are jointly distributed when the number of splits of the tree is fixed. The page also asks whether this law depends on the branching probabilities.

**Model.** Every node of a random binary tree carries a type $j \in \{0,1,2,\dots\}$ (the number of accumulated mutations). In discrete time a node has no offspring with probability $q$ and two offspring with probability $p = 1 - q$. The two offspring of a type-$j$ node have types $0$ (wild type or revertant) and $j+1$ (one more mutation). Let $S$ be the number of non-root nodes with nonzero type (equivalently the number of splits). Let $X^{(k)}$ be the number of non-root nodes of type $k \ge 1$, and let $C_m = \frac{1}{m+1}\binom{2m}{m}$ be the Catalan numbers. Let $\mathbb{P}_j$ be the law started from a root of type $j$. The type configuration is the assignment of types to all nodes of the tree, and $n \ge 1$ and $m \ge 0$ are integers.

**Theorem.** *(Conditional types.)* Under $\mathbb{P}_j$, given $S = m$, the type configuration is uniform over the $C_m$ binary tree shapes with $m$ splits, so the conditional law of $(X^{(1)}, \dots, X^{(n)})$ does not depend on $p, q$.

## Expansion

Given the shape, types are deterministic: along each path a node's type is the number of consecutive "mutant" steps since the last "wild type" step.

## Sources

- Q. Huang and N. Privault, "Binary Galton–Watson trees with mutations", *Communications in Nonlinear Science and Numerical Simulation* 156 (2026), 109623, Theorem 2.2, <https://doi.org/10.1016/j.cnsns.2025.109623> (preprint arXiv:2501.10951).
