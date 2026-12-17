# Two-period collateral economy with debt contracts

There are two dates: the root state $0$ at date $0$ and a finite set $S_T$ of terminal states at date $1$. In the formalization the state space is $\operatorname{Option}(S_T)$, with $\operatorname{none}$ representing the root and $\operatorname{some}(s)$ representing terminal state $s$. There is one perishable consumption good, the numeraire, and one _financial asset_ $Y$, which gives no utility and pays dividends $d_s \ge 0$ of the good in each terminal state $s$, whoever holds it; $p$ is its price at date $0$. Each investor $h$ in a finite set $H$ has a utility $u_h : \mathbb{R} \to \mathbb{R}$ whose restriction to $\mathbb{R}_+$ is differentiable, concave, and strictly increasing (strict monotonicity is used in the optimization steps of the proofs, and does not follow from differentiability and concavity), a real discount factor $\beta_h$ with no additional bound imposed here, subjective probabilities $\gamma^h_s \ge 0$ for $s \in S_T$ with $\sum_{s \in S_T}\gamma^h_s = 1$, expected utility $U_h(c) = u_h(c_0) + \beta_h \sum_{s \in S_T} \gamma^h_s u_h(c_s)$, endowments $e^h_s \ge 0$ of the good in every state and $y^h_{0*} \ge 0$ of the asset, with $\sum_h e^h_0 > 0$ and $\sum_h (e^h_s + d_s y^h_{0*}) > 0$ for every $s \in S_T$.

A _debt contract_ $j > 0$ promises $j$ units of the good in every terminal state and is backed by one unit of $Y$ as collateral; $J$ is the given set of available contracts and $\pi_j$ the price of contract $j$. Loans are nonrecourse, so contract $j$ delivers $\delta_s(j) = \min\{j, d_s\}$ in state $s$; its _loan to value_ is $\mathrm{LTV}_j = \pi_j / p$, defined here for $p > 0$.

At prices $(p, \pi)$, investor $h$'s _budget set_ $B_h(p, \pi)$ is the set of plans

$$(c, y, \varphi) \in \mathbb{R}^{\{0\} \cup S_T}_+ \times \mathbb{R}_+ \times \mathbb{R}^J,$$

where a positive position $\varphi_j$ sells $\varphi_j$ units of contract $j$, and a negative position buys $-\varphi_j$ units, such that

$$c_0 - e^h_0 + p\,(y - y^h_{0*}) \le \sum_{j \in J} \varphi_j \pi_j, \qquad c_s - e^h_s \le y\, d_s - \sum_{j \in J} \varphi_j \min\{j, d_s\} \ (s \in S_T), \qquad \sum_{j \in J} \max\{0, \varphi_j\} \le y.$$

The contract set $J$ need not be finite. All contract sums are unconditional real sums; membership in the budget set additionally requires summability of $\bigl(\varphi_j\pi_j\bigr)_{j\in J}$, of $\bigl(\varphi_j\min\{j,d_s\}\bigr)_{j\in J}$ for every terminal state $s$, and of $\bigl(\max\{0,\varphi_j\}\bigr)_{j\in J}$. For finite $J$, these are the displayed finite sums.

A _collateral equilibrium_ consists of prices $(p, \pi) \in \mathbb{R}_+ \times \mathbb{R}^J_+$ and plans $(c^h, y^h, \varphi^h) \in B_h(p, \pi)$ such that $\sum_h (c^h_0 - e^h_0) = 0$, $\sum_h (c^h_s - e^h_s) = \sum_h y^h d_s$ for every $s \in S_T$, $\sum_h (y^h - y^h_{0*}) = 0$, $\sum_h \varphi^h_j = 0$ for every $j \in J$, and each $(c^h, y^h, \varphi^h)$ maximizes $U_h$ over $B_h(p, \pi)$. For each economy satisfying the preceding assumptions, the defined object is its collateral-equilibrium predicate $C$: for every price pair and collection of investor plans, $C(p,\pi,(c^h,y^h,\varphi^h)_h)$ holds exactly when these defining conditions hold. Equilibrium prices may be zero; the positive-price restriction applies to the associated loan-to-value definition.

In a binomial economy with terminal states $U$ and $D$, let $j^*=\min\{d_U,d_D\}$ be the no-default threshold. If $j^*\in J$, the contract with this promise is the max-min debt contract. In the formalization a binomial labeling is an equivalence $b : S_T \simeq \operatorname{Bool}$, with $\operatorname{true} = U$ and $\operatorname{false} = D$; a promise $j$ never defaults exactly when $j \le j^*$. The source labels the states so that $d_D \le d_U$ (Section 3.2.1, the paragraph before the theorem, and its footnote 13, which also sets aside $d_D = 0$ and $d_D = d_U$ and assumes $0 < d_D < d_U$); with that labelling $j^* = d_D$.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 4.1.2 (the statement of monotonicity, pp. 2215–2216), Section 3.1 (the two-period model of debt: assets, investors, debt contracts, leverage (3), deliveries (6), the budget set and collateral equilibrium) and Section 3.2 (the Binomial No-Default Theorem with its proof, and the Binomial State Pricing Corollary).
