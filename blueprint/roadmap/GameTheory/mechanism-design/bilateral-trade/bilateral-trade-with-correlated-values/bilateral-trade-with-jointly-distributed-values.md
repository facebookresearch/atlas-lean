# Bilateral trade with jointly distributed values

A seller owns one item with value $s \ge 0$ and a buyer has value $b \ge 0$ for it, with $(s, b)$ drawn from a joint distribution $\mathcal F$. A deterministic mechanism $M = (x, p)$ trades ($x(s, b) = 1$) or not and, on trade, the buyer pays $p(s, b)$ to the seller, with $b \ge p(s, b) \ge s$ (ex post individual rationality). The optimal welfare is $\mathrm{OPT}_{\mathcal F} = \mathbb E[\max\{b, s\}]$, the welfare of $M$ is

$$
M_{\mathcal F} = \mathbb E_{(s, b) \sim \mathcal F}[x(s, b) \cdot b + (1 - x(s, b)) \cdot s],
$$

and its approximation ratio is $\mathrm{OPT}_{\mathcal F} / M_{\mathcal F}$. Incentive compatibility is dominant-strategy or Bayesian, the latter taken under the conditional distributions $\mathcal F_{b \mid s}$ and $\mathcal F_{s \mid b}$; a mechanism is *one-sided dominant strategy* incentive compatible if it is dominant-strategy incentive compatible for one player and Bayesian incentive compatible for the other. In the *buyer-offering mechanism*, a buyer with value $b$ makes the seller the take-it-or-leave-it offer $p$ that maximizes $(b - p) \cdot \mathcal F_{s \mid b}(p)$; it is *well defined* when such a maximizer exists for every $b$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 237–246, doi:10.1145/3618260.3649659, Section 2 (p. 239).
