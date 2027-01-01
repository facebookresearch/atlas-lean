# Closed graph theorem

Let $\mathbb K$ be a nontrivially normed field, for example $\mathbb R$ or $\mathbb C$, and let $X$ and $Y$ be complete normed spaces over $\mathbb K$. Let $T:X\to Y$ be a linear map defined on all of $X$. If its graph

$$
\{(x,Tx):x\in X\}
$$

is closed in $X\times Y$ with the product topology, then $T$ is continuous.

## Sources

- The mathlib Community, *mathlib4*, [`LinearMap.continuous_of_isClosed_graph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean#L544-L545 "LinearMap.continuous_of_isClosed_graph").
