# Ramsey's Optimal Commodity Taxation Rule

Ramsey (1927) found how a government that must raise a fixed revenue from per-unit taxes on goods should set the rates so as to minimize the loss to consumers. When demands are independent and goods are produced at constant cost, the optimal proportional tax on each good is inversely proportional to its price elasticity of demand: goods whose demand responds little to price should bear the highest rates, because taxing them causes the least distortion.

## Statement

Specialize the commodity-tax economy of [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md) to one representative consumer with quasi-linear, additively separable utility

$$
U(x_0, x_1, \dots, x_m) = x_0 + \sum_{i=1}^{m} u_i(x_i),
$$

where $x_0$ is the untaxed numeraire and each $u_i$ is twice continuously differentiable with $u_i'' < 0$, and to fixed producer prices $p_i > 0$. At consumer price $q_i = p_i + t_i$ the demand for good $i$ is $x_i(q_i)$, defined by $u_i'(x_i(q_i)) = q_i$, and the consumer's surplus is

$$
S(q) = \sum_{i=1}^{m} \Big( u_i\big(x_i(q_i)\big) - q_i \, x_i(q_i) \Big).
$$

Let $\bar R > 0$ and let $t^*$ maximize $S(p + t)$ subject to $\sum_i t_i x_i(p_i + t_i) \ge \bar R$, at a point where every $q_i^* = p_i + t_i^*$ lies in the open set on which the demands are positive and differentiable. Write $\varepsilon_i = -q_i^* x_i'(q_i^*) / x_i(q_i^*) > 0$ for the price elasticity of demand for good $i$. Then there is a constant $\theta \in (0, 1]$, the same for every good, such that

$$
\frac{t_i^*}{p_i + t_i^*} = \frac{\theta}{\varepsilon_i} \quad \text{for } i = 1, \dots, m.
$$

This is the constant-cost case of Ramsey's rule for independent demands and supplies, in which the optimal tax on each good is proportional to the sum of the reciprocals of its demand and supply elasticities.

## Depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)
- [Deadweight Loss of a Tax](../deadweight-loss-of-a-tax/deadweight-loss.md)

## Proof depends on

- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

**Proof sketch.** Differentiating $S$ and using $u_i'(x_i(q_i)) = q_i$ gives $\partial S / \partial q_i = -x_i$, and the revenue $R(q) = \sum_j t_j x_j(q_j)$ has $\partial R / \partial q_i = x_i + t_i x_i'$. Since $q = p + t$, derivatives in $t$ and in $q$ agree. If $\nabla R(q^*) = 0$, then $t_i^* x_i' = -x_i$ for every $i$ and the claim holds with $\theta = 1$. Otherwise the single constraint is qualified, and the Karush–Kuhn–Tucker conditions give $\lambda \ge 0$ with $\lambda (R(q^*) - \bar R) = 0$ and

$$
-x_i + \lambda \left(x_i + t_i^* x_i'\right) = 0 \quad \text{for every } i.
$$

Here $\lambda > 0$, since $\lambda = 0$ would force $x_i = 0$. Setting $\theta = 1 - 1 / \lambda$, the condition reads $t_i^* x_i' = -\theta x_i$, and dividing by $q_i^* x_i' < 0$ gives $t_i^* / q_i^* = \theta / \varepsilon_i$. If $\theta \le 0$, every $t_i^* \le 0$ and hence $R(q^*) \le 0 < \bar R$, which is infeasible; so $\theta > 0$, and $\theta < 1$ because $\lambda$ is finite.

## Sources

- F. P. Ramsey, "A Contribution to the Theory of Taxation", *The Economic Journal* 37(145):47–61, 1927, [doi:10.2307/2222721](https://doi.org/10.2307/2222721).
- Alan J. Auerbach, "The theory of excess burden and optimal taxation", in *Handbook of Public Economics*, Vol. 1, Ch. 2, pp. 61–127, 1985, [doi:10.1016/s1573-4420(85)80005-7](https://doi.org/10.1016/s1573-4420(85)80005-7).
