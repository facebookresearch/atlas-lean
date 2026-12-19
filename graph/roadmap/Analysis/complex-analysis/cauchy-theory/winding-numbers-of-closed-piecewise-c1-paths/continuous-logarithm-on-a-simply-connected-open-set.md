# A continuous logarithm on a simply connected open set

Let $X$ be a locally path-connected topological space and $U\subseteq X$ a nonempty, open, simply connected set. Let $g:X\to\mathbb C$ be continuous on $U$ and satisfy $g(x)\ne 0$ for every $x\in U$. There is a function $b:X\to\mathbb C$ continuous on $U$ such that

$$
\exp(b(x))=g(x)\qquad(x\in U).
$$

Neither continuity nor the logarithm identity is required outside $U$.

## Sources

- Mathlib, [`Complex.exists_continuousOn_eqOn_exp_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/BranchLogRoot.lean#L32-L62) (hypotheses, statement and proof) and [the nonemptiness convention for simply connected sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean#L137-L148).
