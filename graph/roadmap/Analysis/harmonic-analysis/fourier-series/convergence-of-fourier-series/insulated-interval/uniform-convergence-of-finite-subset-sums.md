# Uniform convergence of finite subset sums under a summable bound

Let $I$ and $X$ be sets, $S\subseteq X$ and $E$ a complete normed additive commutative group. Let $f_i:X\to E$ for $i\in I$ and let $b:I\to\mathbb R$ be summable. If $\|f_i(x)\|\le b_i$ for all $i\in I$ and all $x\in S$, then the functions

$$
x\longmapsto\sum_{i\in F}f_i(x),\qquad F\subseteq I\text{ finite},
$$

converge uniformly on $S$ to $x\mapsto\sum_{i\in I} f_i(x)$ as $F$ increases under inclusion.

## Sources

- Mathlib, [`tendstoUniformlyOn_tsum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/FunctionSeries.lean#L31-L34).
