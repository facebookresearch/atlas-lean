# Diamond–Mirrlees Production Efficiency Theorem

Diamond and Mirrlees (1971) showed that when the government can tax every commodity and private production has constant returns to scale, an optimal tax policy keeps the economy on the frontier of its production set. Taxes should distort consumers' choices, never the allocation of inputs among producers, so public enterprises should face the same prices as private firms and goods traded only between firms should not be taxed.

## Statement

Consider the Diamond–Mirrlees problem of [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md): choose consumer prices $q$ to maximize

$$
\Phi(q) = W\big(V^1(q), \dots, V^H(q)\big) \quad \text{subject to} \quad X(q) \in Y.
$$

Assume that the aggregate net demand $X$ is continuous, that $W$ is strictly increasing in each argument and each $V^h$ is continuous, and let $q^*$ solve the problem. Suppose there is a good $k$ such that lowering $q_k$ slightly below $q_k^*$, with the other consumer prices held fixed, strictly raises $\Phi$; this holds, for example, when every household is a net buyer of good $k$ at $q^*$. Then $X(q^*)$ lies on the boundary of $Y$: the optimal tax policy is production efficient.

If moreover $Y$ is convex, there is a nonzero price vector $\pi$ with $\pi \cdot X(q^*) \ge \pi \cdot y$ for every $y \in Y$. Suppose further that $Y = Y_{\mathrm{pub}} + Y_{\mathrm{priv}}$, where $Y_{\mathrm{pub}}$ is the public production set and the private production set $Y_{\mathrm{priv}}$ is a convex cone, and write $X(q^*) = y_{\mathrm{pub}}^* + y_{\mathrm{priv}}^*$ with $y_{\mathrm{pub}}^* \in Y_{\mathrm{pub}}$ and $y_{\mathrm{priv}}^* \in Y_{\mathrm{priv}}$. Then $y_{\mathrm{pub}}^*$ maximizes $\pi \cdot y$ over $Y_{\mathrm{pub}}$, and $y_{\mathrm{priv}}^*$ maximizes $\pi \cdot y$ over $Y_{\mathrm{priv}}$ with $\pi \cdot y_{\mathrm{priv}}^* = 0$. Hence private producer prices $p$ supporting $Y_{\mathrm{priv}}$ at $y_{\mathrm{priv}}^*$ can be taken proportional to $\pi$: public and private producers face common prices, and a good traded only among producers carries no tax.

## Depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)

## Proof depends on

- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

1. **Efficiency.** Suppose $X(q^*)$ lies in the interior of $Y$. By continuity of $X$, there is $\varepsilon > 0$ such that $X(q)$ remains in $Y$ for every $q$ within $\varepsilon$ of $q^*$. Lowering $q_k$ by less than $\varepsilon$ is then feasible and strictly raises $\Phi$, contradicting the optimality of $q^*$.
2. **Shadow prices.** For convex $Y$, apply the supporting hyperplane theorem at the boundary point $X(q^*)$ to obtain $\pi$; this step needs a page on supporting hyperplanes of convex sets.
3. **Decentralization.** If some $y_{\mathrm{pub}} \in Y_{\mathrm{pub}}$ had $\pi \cdot y_{\mathrm{pub}} > \pi \cdot y_{\mathrm{pub}}^*$, then $y_{\mathrm{pub}} + y_{\mathrm{priv}}^* \in Y$ would have higher value at $\pi$ than $X(q^*)$, a contradiction; the same argument applies to $Y_{\mathrm{priv}}$. A linear function bounded above on a cone has supremum $0$ there, so $\pi \cdot y_{\mathrm{priv}}^* = 0$, and constant-returns private firms maximize profit, at zero profit, at prices proportional to $\pi$.

## Sources

- Peter A. Diamond and James A. Mirrlees, "Optimal Taxation and Public Production I: Production Efficiency", *The American Economic Review* 61(1):8–27, 1971.
- Alan J. Auerbach, "The theory of excess burden and optimal taxation", in *Handbook of Public Economics*, Vol. 1, Ch. 2, pp. 61–127, 1985, [doi:10.1016/s1573-4420(85)80005-7](https://doi.org/10.1016/s1573-4420(85)80005-7).
