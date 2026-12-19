# Almost everywhere differentiability within a set

Let $E$ be a finite-dimensional real normed space with its Borel measurable structure and an additive Haar measure $\mu$. Let $S\subseteq E$ be any set and $f:E\to\mathbb R$. Suppose that for some real $C\ge0$ one has $|f(x)-f(y)|\le C\|x-y\|$ for all $x,y\in S$.

For $\mu$-almost every $x\in E$, if $x\in S$ then $f$ is Fréchet differentiable at $x$ within $S$ over $\mathbb R$. Only increments staying in $S$ enter the differentiability condition. No measurability of $S$ is assumed.

Source: [Mathlib, `LipschitzOnWith.ae_differentiableWithinAt_of_mem_of_real`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L340 "LipschitzOnWith.ae_differentiableWithinAt_of_mem_of_real").
