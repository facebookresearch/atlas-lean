# Two-period collateral economy with debt contracts

There are two dates: the root state $0$ at date $0$ and a finite set $S_T$ of terminal states at date $1$. There is one perishable consumption good, the numeraire, and one *financial asset* $Y$, which gives no utility and pays dividends $d_s \ge 0$ of the good in each terminal state $s$, whoever holds it; $p$ is its price at date $0$. Each investor $h$ in a finite set $H$ has a differentiable, concave, strictly increasing utility $u_h : \mathbb{R}_+ \to \mathbb{R}$ (strict monotonicity is used in the optimization steps of the proofs, and does not follow from differentiability and concavity), a discount factor $\beta_h$, subjective probabilities $\gamma^h_s$ for $s \in S_T$, expected utility $U_h(c) = u_h(c_0) + \beta_h \sum_{s \in S_T} \gamma^h_s u_h(c_s)$, endowments $e^h_s \ge 0$ of the good in every state and $y^h_{0*} \ge 0$ of the asset, with $\sum_h e^h_0 > 0$ and $\sum_h (e^h_s + d_s y^h_{0*}) > 0$ for every $s \in S_T$.

A *debt contract* $j > 0$ promises $j$ units of the good in every terminal state and is backed by one unit of $Y$ as collateral; $J$ is the given set of available contracts and $\pi_j$ the price of contract $j$. Loans are nonrecourse, so contract $j$ delivers $\delta_s(j) = \min\{j, d_s\}$ in state $s$; its *loan to value* is $\mathrm{LTV}_j = \pi_j / p$.

At prices $(p, \pi)$, investor $h$'s *budget set* $B_h(p, \pi)$ is the set of plans

$$(c, y, \varphi) \in \mathbb{R}^{\{0\} \cup S_T}_+ \times \mathbb{R}_+ \times \mathbb{R}^J,$$

where $\varphi_j > 0$ is the number of contracts $j$ sold and $\varphi_j < 0$ the number bought, such that

$$c_0 - e^h_0 + p\,(y - y^h_{0*}) \le \sum_{j \in J} \varphi_j \pi_j, \qquad c_s - e^h_s \le y\, d_s - \sum_{j \in J} \varphi_j \min\{j, d_s\} \ (s \in S_T), \qquad \sum_{j \in J} \max\{0, \varphi_j\} \le y.$$

A *collateral equilibrium* consists of prices $(p, \pi) \in \mathbb{R}_+ \times \mathbb{R}^J_+$ and plans $(c^h, y^h, \varphi^h) \in B_h(p, \pi)$ such that $\sum_h (c^h_0 - e^h_0) = 0$, $\sum_h (c^h_s - e^h_s) = \sum_h y^h d_s$ for every $s \in S_T$, $\sum_h (y^h - y^h_{0*}) = 0$, $\sum_h \varphi^h_j = 0$ for every $j \in J$, and each $(c^h, y^h, \varphi^h)$ maximizes $U_h$ over $B_h(p, \pi)$.

The economy is *binomial* if $S_T = \{U, D\}$; then $j^* = \min\{d_U, d_D\}$, the largest promise that never defaults, is the *max min* debt contract. The source labels the states so that $d_D \le d_U$ (Section 3.2.1, the paragraph before the theorem, and its footnote 13, which also sets aside $d_D = 0$ and $d_D = d_U$ and assumes $0 < d_D < d_U$); with that labelling $j^* = d_D$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 4.1.2 (the statement of monotonicity, pp. 2215–2216), Section 3.1 (the two-period model of debt: assets, investors, debt contracts, leverage (3), deliveries (6), the budget set and collateral equilibrium) and Section 3.2 (the Binomial No-Default Theorem with its proof, and the Binomial State Pricing Corollary).
