# Commodity-tax economy

In the commodity-tax economy there are $m$ taxable goods $i = 1, \dots, m$ and an untaxed numeraire, good $0$, which is labor; its price is $1$ for producers and consumers alike. Producer prices of the goods are $p \in \mathbb{R}^m_{++}$, and consumer prices are $q = p + t \in \mathbb{R}^m_{++}$, where $t \in \mathbb{R}^m$ is the vector of per-unit commodity taxes.

### Households

Each household $h = 1, \dots, H$ has a time endowment $\omega^h > 0$ and a continuous, strictly increasing and strictly quasi-concave utility $u^h(x_0, x_1, \dots, x_m)$ of leisure $x_0 \in [0, \omega^h]$ and goods $(x_1, \dots, x_m) \in \mathbb{R}^m_+$. It has no income other than its wage, so at consumer prices $q$ it chooses leisure and goods to maximize $u^h$ subject to

$$
\sum_{i=1}^{m} q_i x_i \le \omega^h - x_0 .
$$

This budget set is compact and convex, so the choice exists and is unique; write $V^h(q)$ for the maximal utility, the indirect utility, and $(x_0^h(q), x_1^h(q), \dots, x_m^h(q))$ for the choice. The household's net demand is the vector

$$
z^h(q) = \big(x_0^h(q) - \omega^h, \; x_1^h(q), \dots, x_m^h(q)\big) \in \mathbb{R}^{m+1},
$$

whose component $0$ is minus its labor supply, and aggregate net demand is $X(q) = \sum_{h=1}^{H} z^h(q) \in \mathbb{R}^{m+1}$. A social welfare function $W : \mathbb{R}^H \to \mathbb{R}$ is increasing in each argument.

### Technologies and planning problems

- **Linear technology.** Each unit of good $i$ is produced with $p_i$ units of labor, and the government must raise revenue $\bar R > 0$, measured in labor. A tax vector $t$ with $p + t \in \mathbb{R}^m_{++}$ is feasible when

    $$
    \sum_{i=1}^{m} t_i X_i(p + t) \ge \bar R .
    $$

    The *Ramsey problem* is to maximize $W\big(V^1(p + t), \dots, V^H(p + t)\big)$ over feasible $t$.
- **General technology.** Aggregate production possibilities, public and private, form a production set $Y \subseteq \mathbb{R}^{m+1}$ of net output vectors, with labor input counted negatively in component $0$; the resources the government uses are part of $Y$. When every good can be taxed and private production has constant returns to scale, so that private profits are zero, the government in effect chooses the consumer prices $q \in \mathbb{R}^m_{++}$ directly, and the *Diamond–Mirrlees problem* is to maximize $W\big(V^1(q), \dots, V^H(q)\big)$ subject to the production feasibility condition $X(q) \in Y$.

With binding budgets $X_0(q) + \sum_i q_i X_i(q) = 0$, so the linear technology is the special case $Y = \lbrace y \in \mathbb{R}^{m+1} : y_0 + \sum_i p_i y_i + \bar R \le 0 \rbrace$ of the general one with producer prices held at $p$.

## Sources

- F. P. Ramsey, "A Contribution to the Theory of Taxation", *The Economic Journal* 37(145):47–61, 1927, [doi:10.2307/2222721](https://doi.org/10.2307/2222721).
- Peter A. Diamond and James A. Mirrlees, "Optimal Taxation and Public Production I: Production Efficiency", *The American Economic Review* 61(1):8–27, 1971.
- Alan J. Auerbach, "The theory of excess burden and optimal taxation", in *Handbook of Public Economics*, Vol. 1, Ch. 2, pp. 61–127, 1985, [doi:10.1016/s1573-4420(85)80005-7](https://doi.org/10.1016/s1573-4420(85)80005-7).
