# Atkinson–Stiglitz uniform commodity taxation theorem

Work in the Atkinson–Stiglitz variant of the [Mirrlees income-tax economy](mirrlees-income-tax-economy.md): goods $x \in \mathbb{R}^m_+$ are produced at fixed producer prices $p \in \mathbb{R}^m_{++}$, and the government chooses an income tax schedule $T$, with values in $\mathbb{R} \cup \lbrace +\infty \rbrace$, and a commodity tax vector $t$, so that an individual of skill $n$ solves

$$
\max_{x, z} \; u\left(x, \frac{z}{n}\right) \quad \text{subject to} \quad (p + t) \cdot x \le z - T(z), \quad z \in [0, n).
$$

Assume that utility is weakly separable between goods and labor with a common subutility,

$$
u(x, y) = \hat u\big(v(x), y\big) \quad \text{for every individual},
$$

with $v$ continuous and locally nonsatiated and $\hat u$ strictly increasing in its first argument. Then, in the form due to Laroque (2005), for every feasible pair $(T, t)$, that is, one with $p + t \in \mathbb{R}^m_{++}$ under which every skill type has an optimal choice with integrable earnings and producer-price expenditure and the resource constraint holds, there is an income tax $\tilde T$ such that, with $t = 0$, every skill type attains the same utility as under $(T, t)$ and, when each type keeps the earnings it chose under $(T, t)$, which remains optimal, the government raises at least as much revenue. Hence differential commodity taxes cannot raise social welfare above what the income tax achieves alone: if the joint problem has an optimum, it has one with $t = 0$, so taxing all goods at a common proportional rate loses nothing. This is the theorem of Atkinson and Stiglitz (1976) that commodity taxes are redundant beside an optimal nonlinear income tax under weak separability with a common subutility.

## Depends on

- [Mirrlees income-tax economy](mirrlees-income-tax-economy.md)

## Proof depends on

- [Least cost of reaching a target utility](../../consumer-theory/expenditure-function/expenditure.md)

## Expansion

1. **Separable demands.** Under weak separability, the individual's choice of goods given net income $I \ge 0$ solves $\max v(x)$ subject to $(p + t) \cdot x \le I$, which does not depend on skill or labor; the budget set is compact, so the maximum $\gamma(p + t, I)$ is attained. Let $e(p, \gamma) = \inf \lbrace p \cdot x : x \in \mathbb{R}^m_+, \, v(x) \ge \gamma \rbrace$ be the expenditure function of the linked page, for the utility $v$ on the consumption set $\mathbb{R}^m_+$.
2. **The identity $\gamma(p, e(p, \gamma)) = \gamma$.** Let $\gamma$ be a value of $v$ with $\gamma \ge v(0)$, as every $\gamma(p + t, I)$ is. The set $\lbrace x \in \mathbb{R}^m_+ : v(x) \ge \gamma, \, p \cdot x \le M \rbrace$ is compact for large $M$ and nonempty, so the infimum $e(p, \gamma)$ is attained at some $x$ with $v(x) \ge \gamma$, which gives $\gamma(p, e(p, \gamma)) \ge \gamma$. Conversely, if some $x$ with $p \cdot x \le e(p, \gamma)$ had $v(x) > \gamma$, then either $x \ne 0$, and by continuity $v(\lambda x) > \gamma$ for some $\lambda < 1$ with $p \cdot \lambda x < e(p, \gamma)$, contradicting the minimality of $e(p, \gamma)$; or $x = 0$, so $e(p, \gamma) = 0$ and only $0$ is affordable, giving $v(0) > \gamma$, contrary to $\gamma \ge v(0)$. Hence $\gamma(p, e(p, \gamma)) = \gamma$.
3. **The replacement income tax.** Define $\tilde T$ by $z - \tilde T(z) = e\big(p, \gamma(p + t, z - T(z))\big)$ for every earnings level $z$ with $z - T(z) \ge 0$, and $\tilde T(z) = T(z)$ at other earnings levels, which leave no affordable bundle under either schedule. By step 2, under $(\tilde T, 0)$ an individual who earns $z$ reaches exactly the subutility $\gamma(p + t, z - T(z))$ available under $(T, t)$, so every type faces the same menu of pairs of subutility and labor, attains the same utility and can keep the same earnings choice.
4. **Revenue.** A type earning $z$ under $(T, t)$ buys a bundle $x$ with $(p + t) \cdot x = z - T(z)$ and $v(x) = \gamma(p + t, z - T(z))$, and the government collects $T(z) + t \cdot x = z - p \cdot x$ from it. Under $\tilde T$ it collects $z - e(p, \gamma) \ge z - p \cdot x$, since $x$ reaches the subutility $\gamma$ at producer cost $p \cdot x$. Integrating over types gives at least as much revenue.

Atkinson and Stiglitz's original argument instead writes the Lagrangian of the joint problem under smoothness and interiority conditions and shows that the first-order condition for each $t_i$ holds at $t = 0$ once the income tax is optimally adjusted.

## Sources

- A. B. Atkinson and J. E. Stiglitz, "The design of tax structure: Direct versus indirect taxation", *Journal of Public Economics* 6(1–2):55–75, 1976, [doi:10.1016/0047-2727(76)90041-4](https://doi.org/10.1016/0047-2727(76)90041-4).
- Guy Laroque, "Indirect taxation is superfluous under separability and taste homogeneity: A simple proof", *Economics Letters* 87(1):141–144, 2005, [doi:10.1016/j.econlet.2004.10.010](https://doi.org/10.1016/j.econlet.2004.10.010).
