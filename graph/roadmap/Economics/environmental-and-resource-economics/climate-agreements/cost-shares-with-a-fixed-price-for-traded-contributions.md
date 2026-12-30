# Cost shares with a fixed price for traded contributions

Let $n\ge1$, let $g:\mathbb R\to\mathbb R$ be convex and differentiable, and let $Q^\star\in\mathbb R$ with $\gamma^\star=g'(Q^\star)>0$. Let $w_1,\dots,w_n\ge0$ with $\sum_iw_i=1$, and for $q\in\mathbb R^n$ with total $Q=\sum_iq_i$ put

$$
c_i(q)=w_i\,g(Q)+\gamma^\star(q_i-w_iQ).
$$

So player $i$ bears the share $w_i$ of the total cost $g(Q)$ and buys the difference between its contribution $q_i$ and the share $w_iQ$ at the fixed price $\gamma^\star$, or sells it if the difference is negative. Then:

1. $\sum_ic_i(q)=g(Q)$ for all $q$.
2. For all targets $q_1^\star,\dots,q_n^\star$ with total $Q^\star$, $\gamma^\star$ is a [cost sensitivity at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md) for these costs.
3. Let $f_1,\dots,f_n:\mathbb R\to\mathbb R$ be differentiable and concave with $f_i'(Q^\star)\ge0$, and let $Q^\star$ maximize $\sum_if_i(Q)-g(Q)$ over $Q\in\mathbb R$. Then $\sum_if_i'(Q^\star)=\gamma^\star$, and the target gives no incentive to contribute more.

For example $f_i(Q)=b_iQ$ with $b_i>0$ and $g(Q)=Q^2/2$ satisfy the hypotheses with $Q^\star=\gamma^\star=\sum_ib_i$.

## Depends on

- [Public good game with a cost sensitivity at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md)

## Proof depends on

- [Convex differentiable functions lie above their tangent lines](../../../Analysis/operator-theory/eigenvalue-inequalities/peierls-and-klein-inequalities/add-deriv-mul-sub-le-of-convex-on.md), for $g$ at $Q^\star$
- The derivative of a differentiable function on $\mathbb R$ is $0$ at a maximum (`IsLocalMax.deriv_eq_zero` in Mathlib), for item 3

## Expansion

Compare the costs with the example of an emissions market in the framework of the cited article, where the price may depend on the total contribution.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, *Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games*, *Proceedings of the National Academy of Sciences* **108** (2011), no. 38, 15739–15744, <https://doi.org/10.1073/pnas.1106265108>, *Framework*, *The Public Good Game*: background, for shared total costs and traded contributions.
- The costs with a fixed price, the three items and their proofs are derived here.
