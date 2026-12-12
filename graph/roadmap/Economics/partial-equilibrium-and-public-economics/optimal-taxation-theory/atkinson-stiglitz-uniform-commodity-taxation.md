# Atkinson–Stiglitz Uniform Commodity Taxation Theorem

Atkinson and Stiglitz (1976) asked when a government that already levies an optimal nonlinear income tax gains anything from taxing different goods at different rates. They showed that when preferences are weakly separable between goods and labor, with the same subutility over goods for everyone, commodity taxes add nothing: the income tax alone attains the optimum, so goods should be taxed uniformly. Laroque (2005) gave a short proof that needs no differentiability: any commodity tax can be replaced by an income tax that leaves every type equally well off and raises at least as much revenue.

## Statement

Work in the Atkinson–Stiglitz variant of the Mirrlees income-tax economy in [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md): goods $x \in \mathbb{R}^m_+$ are produced at fixed producer prices $p \in \mathbb{R}^m_{++}$, and the government chooses a nonlinear income tax $T$ and a commodity tax vector $t$, so that an individual of skill $n$ solves

$$
\max_{x, z} \; u\left(x, \frac{z}{n}\right) \quad \text{subject to} \quad (p + t) \cdot x \le z - T(z).
$$

Assume that utility is weakly separable between goods and labor with a common subutility,

$$
u(x, y) = \hat u\big(g(x), y\big) \quad \text{for every individual},
$$

with $g$ continuous and locally nonsatiated and $\hat u$ strictly increasing in its first argument. Then, in the form due to Laroque (2005), for every feasible pair $(T, t)$, that is, one with $p + t \in \mathbb{R}^m_{++}$ under which every skill type has an optimal choice with integrable earnings and producer-price expenditure and the resource constraint holds, there is an income tax $\tilde T$ such that, with $t = 0$, every skill type attains the same utility as under $(T, t)$ and, when each type keeps the earnings it chose under $(T, t)$, which remains optimal, the government raises at least as much revenue. Hence differential commodity taxes cannot raise social welfare above what the income tax achieves alone: if the joint problem has an optimum, it has one with $t = 0$, so taxing all goods at a common proportional rate loses nothing.

## Depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)

## Proof depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)

## Expansion

1. **Separable demands.** Under weak separability, the individual's choice of goods given net income $I$ solves $\max g(x)$ subject to $(p + t) \cdot x \le I$, which does not depend on skill or labor. Let $\gamma(p + t, I)$ be the maximal subutility and $e(p, \gamma) = \min \lbrace p \cdot x : g(x) \ge \gamma \rbrace$ the expenditure needed at producer prices; continuity and local nonsatiation of $g$ give $\gamma(p, e(p, \gamma)) = \gamma$.
2. **The replacement income tax.** Define $\tilde T$ by $z - \tilde T(z) = e\big(p, \gamma(p + t, z - T(z))\big)$ for every earnings level $z$ with $z - T(z) \ge 0$, and $\tilde T(z) = T(z)$ at other earnings levels, which leave no affordable bundle under either schedule. Under $(\tilde T, 0)$, an individual who earns $z$ reaches exactly the subutility $\gamma(p + t, z - T(z))$ available under $(T, t)$, so every type faces the same menu of pairs of subutility and labor, attains the same utility and can keep the same earnings choice.
3. **Revenue.** A type earning $z$ under $(T, t)$ buys a bundle $x$ with $(p + t) \cdot x = z - T(z)$ and $g(x) = \gamma(p + t, z - T(z))$, and the government collects $T(z) + t \cdot x = z - p \cdot x$ from it. Under $\tilde T$ it collects $z - e(p, \gamma) \ge z - p \cdot x$, since $x$ reaches the subutility $\gamma$ at producer cost $p \cdot x$. Integrating over types gives at least as much revenue.

Atkinson and Stiglitz's original argument instead writes the Lagrangian of the joint problem under smoothness and interiority conditions and shows that the first-order condition for each $t_i$ holds at $t = 0$ once the income tax is optimally adjusted.

## Sources

- A. B. Atkinson and J. E. Stiglitz, "The design of tax structure: Direct versus indirect taxation", *Journal of Public Economics* 6(1–2):55–75, 1976, [doi:10.1016/0047-2727(76)90041-4](https://doi.org/10.1016/0047-2727(76)90041-4).
- Guy Laroque, "Indirect taxation is superfluous under separability and taste homogeneity: A simple proof", *Economics Letters* 87(1):141–144, 2005, [doi:10.1016/j.econlet.2004.10.010](https://doi.org/10.1016/j.econlet.2004.10.010).
