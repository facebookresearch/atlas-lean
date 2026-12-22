# Diamond–Mirrlees production efficiency theorem

Consider the Diamond–Mirrlees problem of the [commodity-tax economy](commodity-tax-economy.md): choose consumer prices $q \in \mathbb{R}^m_{++}$ to maximize

$$
\Phi(q) = W\big(V^1(q), \dots, V^H(q)\big) \quad \text{subject to} \quad X(q) \in Y,
$$

where $X(q) \in \mathbb{R}^{m+1}$ is aggregate net demand, labor included, and $Y \subseteq \mathbb{R}^{m+1}$ is the production set. Assume that $X$ is continuous, that $W$ is strictly increasing in each argument and each $V^h$ is continuous, and let $q^*$ solve the problem. Suppose there is a good $k \in \lbrace 1, \dots, m \rbrace$ such that lowering $q_k$ slightly below $q_k^*$, with the other consumer prices held fixed, strictly raises $\Phi$; this holds, for example, when every household is a net buyer of good $k$ at $q^*$. Then $X(q^*)$ lies on the boundary of $Y$: the optimal tax policy is production efficient.

If moreover $Y$ is convex, there is a nonzero price vector $\pi \in \mathbb{R}^{m+1}$ with $\pi \cdot X(q^*) \ge \pi \cdot y$ for every $y \in Y$. Suppose further that $Y = Y_{\mathrm{pub}} + Y_{\mathrm{priv}}$, where $Y_{\mathrm{pub}}$ is the public production set and the private production set $Y_{\mathrm{priv}}$ is a convex cone, and write $X(q^*) = y_{\mathrm{pub}}^* + y_{\mathrm{priv}}^*$ with $y_{\mathrm{pub}}^* \in Y_{\mathrm{pub}}$ and $y_{\mathrm{priv}}^* \in Y_{\mathrm{priv}}$. Then $y_{\mathrm{pub}}^*$ maximizes $\pi \cdot y$ over $Y_{\mathrm{pub}}$, and $y_{\mathrm{priv}}^*$ maximizes $\pi \cdot y$ over $Y_{\mathrm{priv}}$ with $\pi \cdot y_{\mathrm{priv}}^* = 0$. Hence private producer prices supporting $Y_{\mathrm{priv}}$ at $y_{\mathrm{priv}}^*$ can be taken proportional to $\pi$, so public and private producers share the same supporting prices and marginal rates of transformation: taxes should distort consumers' choices, never the allocation of inputs among producers.

## Depends on

- [Commodity-tax economy](commodity-tax-economy.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Expansion

1. **Efficiency.** Suppose $X(q^*)$ lies in the interior of $Y$. By continuity of $X$, there is $\varepsilon > 0$ such that $X(q)$ remains in $Y$ for every $q$ within $\varepsilon$ of $q^*$. Lowering $q_k$ by less than $\varepsilon$ is then feasible and strictly raises $\Phi$, contradicting the optimality of $q^*$.
2. **Shadow prices.** Let $Y$ be convex. If $Y$ has nonempty interior, its interior is an open convex set disjoint from $\lbrace X(q^*) \rbrace$ by step 1, so Hahn–Banach separation gives a nonzero linear functional $y \mapsto \pi \cdot y$ and a number $u$ with $\pi \cdot a < u \le \pi \cdot X(q^*)$ for every interior point $a$; since a convex subset of $\mathbb{R}^{m+1}$ with nonempty interior lies in the closure of its interior, $\pi \cdot y \le \pi \cdot X(q^*)$ for every $y \in Y$. If $Y$ has empty interior, it lies in a proper affine subspace of $\mathbb{R}^{m+1}$, and any nonzero normal vector $\pi$ of that subspace satisfies $\pi \cdot y = \pi \cdot X(q^*)$ for every $y \in Y$.
3. **Decentralization.** If some $y_{\mathrm{pub}} \in Y_{\mathrm{pub}}$ had $\pi \cdot y_{\mathrm{pub}} > \pi \cdot y_{\mathrm{pub}}^*$, then $y_{\mathrm{pub}} + y_{\mathrm{priv}}^* \in Y$ would have higher value at $\pi$ than $X(q^*)$, a contradiction; the same argument applies to $Y_{\mathrm{priv}}$. A linear function bounded above on a cone has supremum $0$ there, so $\pi \cdot y_{\mathrm{priv}}^* = 0$, and constant-returns private firms maximize profit, at zero profit, at prices proportional to $\pi$.

## Sources

- Peter A. Diamond and James A. Mirrlees, "Optimal Taxation and Public Production I: Production Efficiency", *The American Economic Review* 61(1):8–27, 1971; Section IV, Lemma 1 and Theorem 4, for efficiency.
- Alan J. Auerbach, "The theory of excess burden and optimal taxation", in *Handbook of Public Economics*, Vol. 1, Ch. 2, pp. 61–127, 1985, [doi:10.1016/s1573-4420(85)80005-7](https://doi.org/10.1016/s1573-4420(85)80005-7).
