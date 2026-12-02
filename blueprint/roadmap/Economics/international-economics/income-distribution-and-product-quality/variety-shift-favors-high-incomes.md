# A shift of variety toward high quality favors high incomes

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md) with two quality levels $0 < L < H$, write $\phi_q(y) = e^{(y - c_q)q - \theta_q}$, and for positive $(m_L, m_H)$ and $(m'_L, m'_H)$ (numbers of varieties, or effective numbers in a trading country, before and after a change) let $v(y) = m_H^{\theta_H}\phi_H(y) + m_L^{\theta_L}\phi_L(y)$ and $v'(y)$ likewise, the index with which, in the source, the average welfare of consumers with income $y$ increases. Suppose $m'_H \ge m_H$ and $m'_L \le m_L$, not both with equality.

**Theorem.**

1. $y \mapsto v'(y)/v(y)$ is strictly increasing on $\mathbb R$. Hence the incomes with $v'(y) > v(y)$ form an interval unbounded above (possibly empty or all of $\mathbb R$), and the incomes with $v'(y) < v(y)$ form an interval unbounded below.
2. If $m'_H > m_H$, then $v'(y) > v(y)$ for all sufficiently high incomes $y$.
3. Consequently: (a) in autarky, under an upward first-order shift of the income distribution, as in [upward shift in incomes and the numbers of varieties in autarky](income-shift-and-autarky-varieties.md), the incomes whose index falls (if any) are all those below a critical income, and all sufficiently high incomes gain; (b) in each country of the two-quality trade equilibrium, a fall in $t_H$ alone, as in part 1 of [effects of lower trade costs in the two-quality trade equilibrium](effects-of-lower-trade-costs.md), has the same pattern, and a fall in $t_L$ alone has the mirror pattern (the incomes that gain form an interval unbounded below, and all sufficiently low incomes gain).

**Proof.** (1) With $a = (m'_H/m_H)^{\theta_H} \ge 1 \ge b = (m'_L/m_L)^{\theta_L}$ and $a > b$, and with $\rho_H(y) = m_H^{\theta_H}\phi_H(y)/v(y)$ and $\rho_L = 1 - \rho_H$, we have $v'(y)/v(y) = a\rho_H(y) + b\rho_L(y) = b + (a - b)\rho_H(y)$. Now

$$\rho_H(y) = 1/\bigl(1 + (m_L^{\theta_L}/m_H^{\theta_H})e^{-(H - L)y - \kappa}\bigr)$$

with $\kappa = c_LL - c_HH + \theta_L - \theta_H$, which is strictly increasing in $y$ because $H > L$. So $v'/v$ is strictly increasing, and the two sets are an upper and a lower interval.

(2) As $y \to \infty$, $\rho_H(y) \to 1$, so $v'(y)/v(y) \to a > 1$.

(3) (a) That page gives $n'_H > n_H$ and $n'_L < n_L$; apply (1) and (2). (b) Part 1 of that page gives, in each country, $\tilde n'_H > \tilde n_H$ and $\tilde n'_L < \tilde n_L$ when only $t_H$ falls; apply (1) and (2). When only $t_L$ falls the inequalities are reversed; apply (1) and (2) with the roles of $H$ and $L$ exchanged and $y$ replaced by $-y$, using that $\rho_L(y) \to 1$ as $y \to -\infty$.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)
- [Upward shift in incomes and the numbers of varieties in autarky](income-shift-and-autarky-varieties.md)
- [Effects of lower trade costs in the two-quality trade equilibrium](effects-of-lower-trade-costs.md)

## Proof depends on

- [Upward shift in incomes and the numbers of varieties in autarky](income-shift-and-autarky-varieties.md)
- [Effects of lower trade costs in the two-quality trade equilibrium](effects-of-lower-trade-costs.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: p. 735 (after an upward shift of the income distribution, "the associated composition effect must benefit the members of the highest-income group (on average)"; "If there are income groups that lose ... it will be all groups with income less than or equal to some critical value"), p. 742 ("a fall in $\tau_H$ augments the average welfare of the wealthiest consumers in each country but may bring harm to income groups below some critical level"), and p. 741 (the index $v^k(y)$ and the analogous effects of a fall in the cost of low-quality goods). The source argues locally through (13) and (17) and speaks of a highest-income group $y_{\max}$; the page states a discrete comparison for the index on the whole real line of incomes (gains for all *sufficiently high* incomes, which need not include the top of a bounded income support). The source's possibility claims ("may bring harm") are not stated. Read in the published version (extracted text).
