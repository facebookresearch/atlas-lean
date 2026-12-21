# Derivative of the exponential curve in a Banach algebra

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $\mathcal A$ be a complete normed ring that is a normed algebra over $\mathbb K$, and let $x \in \mathcal A$. Write $\exp y = \sum_{k \ge 0} y^k / k!$ for $y \in \mathcal A$. Then for every $t \in \mathbb K$ the map $u \mapsto \exp(u x)$ from $\mathbb K$ to $\mathcal A$ has derivative $\exp(t x)\, x$ at $t$.

## Sources

- Mathlib, [`hasDerivAt_exp_smul_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L381 "hasDerivAt_exp_smul_const").
