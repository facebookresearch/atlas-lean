# Kamiya globally stable price adjustment

There is a single price adjustment rule, computed from excess demand and its derivative, that converges to a Walrasian equilibrium from almost every starting price in every smooth exchange economy.

**Setting.** Let $\Delta^\circ$ be the open price simplex in $\mathbb{R}^\ell$, $\ell\ge 2$. Consider exchange economies whose excess demand $z:\Delta^\circ\to\mathbb{R}^\ell$ is $C^2$, satisfies Walras' law, is bounded below, and satisfies $\|z(p)\|\to\infty$ as $p\to\partial\Delta$.

**Theorem (Kamiya 1990).** There is a rule assigning to each such $z$ and starting price $p^0\in\Delta^\circ$ a differential equation on $\Delta^\circ$, whose velocity at $p$ is computed from $p$, $p^0$, $z(p)$ and $Dz(p)$ only, such that for every such economy and almost every $p^0\in\Delta^\circ$ the solution from $p^0$ exists for all $t\ge 0$ and converges to some $p^*$ with

$$
z(p^*)=0 .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Build a homotopy joining a trivial system whose unique zero is $p^0$ to the system $z(p)=0$.
- By a parametric transversality argument, for almost every $p^0$ the zero set of the homotopy is a smooth arc starting at $p^0$.
- The boundary behavior of $z$ confines the arc to a compact part of $\Delta^\circ$, so it reaches the end of the homotopy at an equilibrium.
- Reparametrize the arc as a trajectory in price space, which defines the adjustment rule.

## Sources

- [Kamiya, K. (1990). A Globally Stable Price Adjustment Process. Econometrica 58, 1481-1485.](https://doi.org/10.2307/2938327)
