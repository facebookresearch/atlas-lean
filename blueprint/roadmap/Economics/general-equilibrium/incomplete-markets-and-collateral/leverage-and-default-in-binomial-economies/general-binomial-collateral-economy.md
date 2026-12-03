# General binomial collateral economy

**Tree, goods and assets.** Uncertainty is a finite tree $S$ of states:

- a root $0$ and terminal states $S_T$;
- dates $t(s)$ with $t(0) = 0$;
- for each $s \ne 0$, a unique immediate predecessor $s^*$, and for each $s \in S \setminus S_T$, a set $S(s)$ of immediate successors.

There are consumption goods $\ell \in \{1, \dots, L\}$ and *financial assets* $k \in \{1, \dots, K\}$. Asset $k$ pays dividends $d^k_s \in \mathbb{R}^L_+$ in each state $s$ to whoever held it at $s^*$, and gives no utility. Write $d_s$ for the $L \times K$ matrix with columns $d^k_s$. Prices are:

- $q_s \in \mathbb{R}^L_+$ for goods in every state;
- $p_s \in \mathbb{R}^K_+$ for assets in every nonterminal state. This page reads $p_s = 0$ for terminal states $s \in S_T$, and uses these values in deliveries.

**Investors.** Each investor $h$ in a finite set $H$ has:

- a differentiable, concave utility $u_h : \mathbb{R}^L_+ \to \mathbb{R}$ with $u_h(x) > u_h(x')$ whenever $x \gg x'$ (the source's "more of every good is strictly better");
- a discount factor $\beta_h$;
- probabilities $\gamma^h_s$ of reaching $s$ from $s^*$, with $\bar\gamma^h_s$ the product of $\gamma^h_\sigma$ along the path from $0$ to $s$;
- expected utility

    $$U_h(c) = u_h(c_0) + \sum_{s \ne 0} \beta_h^{t(s)} \bar\gamma^h_s u_h(c_s);$$

- endowments $e^h_s \in \mathbb{R}^L_+$ of goods in every state and $y^h_{0*} \in \mathbb{R}^K_+$ of assets at the start of date $0$.

Goods are present in every state: $\sum_h (e^h_s + d_s y^h_{0*}) \gg 0$ for all $s$.

**Production.**

- *Inter-period:* for each $s \ne 0$, a concave $F^h_s : \mathbb{R}^L_+ \to \mathbb{R}^L_+$ turns the goods $h$ consumes at $s^*$ into goods at $s$.
- *Intra-period:* a set $Z^h_s \subseteq \mathbb{R}^{L + K}$ of feasible plans $z = (z_c, z_y)$ at $s$, with inputs negative and outputs positive.

Assets are perfectly durable, and their dividends do not depend on who holds them.

**Contracts.** A contract $j \in J$ has:

- an issue state $s(j) \in S \setminus S_T$;
- a collateral asset $k(j)$;
- promises $j_{s'} \in \mathbb{R}^L_+$ in the immediate successors $s' \in S(s(j))$, and nothing elsewhere.

Write $J^k_s$ for the contracts issued at $s$ on asset $k$, $J_s = \bigcup_k J^k_s$, and $\pi_j$ for the price of $j$ at $s(j)$. Selling $j$ requires holding one unit of $k(j)$. Loans are nonrecourse, so $j$ delivers

$$\delta_{s'}(j) = \min\bigl\{q_{s'} \cdot j_{s'},\ p_{s' k(j)} + q_{s'} \cdot d^{k(j)}_{s'}\bigr\} \qquad (s' \in S(s(j))).$$

**Loan to value.** The loan to value of $j$ is $\mathrm{LTV}_j = \pi_j / p_{s(j) k(j)}$, its margin $m_j = 1 - \mathrm{LTV}_j$, and its leverage $1/m_j$. For asset $k$ at state $s$, with trades $\varphi^h$ and holdings $y^h_{sk}$, let $\sigma^k_s = \sum_h \sum_{j \in J^k_s} \max\{0, \varphi^h_j\}$. The average and diluted loans to value are

$$\mathrm{LTV}^k_s = \frac{\sum_h \sum_{j \in J^k_s} \max\{0, \varphi^h_j\}\, \pi_j}{\sigma^k_s\, p_{sk}}, \qquad \mathrm{DLTV}^k_s = \frac{\sum_h \sum_{j \in J^k_s} \max\{0, \varphi^h_j\}\, \pi_j}{\sum_h y^h_{sk}\, p_{sk}},$$

and the investor versions $\mathrm{LTV}^h_s$ and $\mathrm{DLTV}^h_s$ are defined in the same way, summing over $k$ and the contracts of $h$ alone. Each is defined when its denominator is positive.

**Budget set.** At prices $(q, p, \pi)$, $B_h(q, p, \pi)$ is the set of plans $(z_c, z_y, c, y, \varphi)$ with

$$(z_{sc}, z_{sy}) \in \mathbb{R}^L \times \mathbb{R}^K, \quad c_s \in \mathbb{R}^L_+, \quad y_s \in \mathbb{R}^K_+ \quad (s \in S), \qquad \varphi \in \prod_{s \in S \setminus S_T} \mathbb{R}^{J_s},$$

such that, for every $s \in S$:

- the budget constraint

    $$q_s \cdot \bigl(c_s - e^h_s - F^h_s(c_{s^*}) - z_{sc}\bigr) + p_s \cdot (y_s - y_{s^*} - z_{sy}) \le q_s \cdot d_s\, y_{s^*} + \sum_{j \in J_s} \varphi_j \pi_j - \sum_{k} \sum_{j \in J^k_{s^*}} \varphi_j \min\bigl\{q_s \cdot j_s,\ p_{sk} + q_s \cdot d^k_s\bigr\}$$

    holds;

- $(z_{sc}, z_{sy}) \in Z^h_s$;
- the collateral constraint $\sum_{j \in J^k_s} \max\{0, \varphi_j\} \le y_{sk}$ holds for every $k$, if $s \notin S_T$.

The conventions at the root are $c_{0^*} = 0$, $J^k_{0^*} = \emptyset$ and $y_{0^*} = y^h_{0*}$. This page reads $F^h_0(c_{0^*})$ as $0$, since $F^h_s$ is defined only for $s \ne 0$.

**Collateral equilibrium.** A *collateral equilibrium* consists of prices $(q, p, \pi)$, with $\pi_j \ge 0$, and plans $(z^h, c^h, y^h, \varphi^h)_{h \in H}$ such that:

1. for all $s$,

    $$\sum_h \bigl(c^h_s - e^h_s - F^h_s(c^h_{s^*}) - z^h_{sc}\bigr) = \sum_h d_s\, y^h_{s^*};$$

2. $\sum_h (y^h_s - y^h_{s^*} - z^h_{sy}) = 0$ for all $s \in S \setminus S_T$;
3. $\sum_h \varphi^h_j = 0$ for all $j \in J_s$ and all $s$;
4. $(z^h, c^h, y^h, \varphi^h) \in B_h(q, p, \pi)$ for every $h$;
5. each plan maximizes $U_h$ over $B_h(q, p, \pi)$.

The economy is *binomial* if $S(s) = \{sU, sD\}$ for every $s \in S \setminus S_T$. With a single good, a single asset, two dates, no production ($F^h_s = 0$, $Z^h_s = \{0\}$) and noncontingent promises it reduces to the [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 4.1, the general binomial model (time and assets, investors and utility (7), production, collateral and contracts, leverage (8)–(10), delivery (11), the budget set and collateral equilibrium), pp. 2215–2218.
