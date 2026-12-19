# Binomial state pricing

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. The max min contract is $j^* = d_D$; suppose that $j^* \in J$. Suppose also that $\beta_h \gamma^h_U > 0$ and $\beta_h \gamma^h_D > 0$ for every investor $h$, and that $\sum_{h \in H} y^h_{0*} > 0$.

Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and let $a, b$ be its state prices, the unique numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b) j^*$. For $j \in J$ put

$$\pi'_j = a \min\{j, d_U\} + b \min\{j, d_D\}.$$

**Theorem.** We have $a > 0$ and $b > 0$, and $\pi'_j = \pi_j$ for every contract $j$ traded in the given equilibrium and for $j = j^*$. Moreover, there are holdings $\bar y^h \ge 0$ and trades $\bar\varphi^h$ with $\bar\varphi^h_j = 0$ for $j \ne j^*$ such that

$$\bigl((p, \pi'), (c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$$

is a collateral equilibrium. It has the given consumptions, it trades only $j^*$, on which there is no default, and all of its prices are given by the state prices $a > 0$, $b > 0$, which are the only numbers with $p = a d_U + b d_D$ and $\pi'_j = a \min\{d_U, j\} + b \min\{d_D, j\}$ for all $j \in J$.

**Proof.**

1. By [state prices of a binomial collateral equilibrium](payoff-cone-of-collateralized-portfolios.md), parts 3 and 5, $a > 0$ and $b > 0$, and $\pi'_j = \pi_j$ for every traded $j$. Also $\pi'_{j^*} = (a + b) j^* = \pi_{j^*}$. So $\pi' \in \mathbb{R}^J_+$.

2. Take $\bar y^h, \bar\varphi^h$ from the [binomial no-default theorem](binomial-no-default-theorem.md). Then $\bigl((p, \pi), (c^h, \bar y^h, \bar\varphi^h)_h\bigr)$ is a collateral equilibrium in which only $j^*$ is traded. Changing $\pi$ to $\pi'$ changes neither the market clearing conditions nor the budget constraints of the plans $(c^h, \bar y^h, \bar\varphi^h)$, because these involve only the price of $j^*$. So each such plan lies in $B_h(p, \pi')$.

3. *Optimality at the new prices.* Let $(c, y, \varphi) \in B_h(p, \pi')$.
    - Its portfolio is collateralized, so by part 1 of the state-price lemma its payoff $w = w(y, \varphi)$ satisfies $w_U \ge w_D \ge 0$.
    - Its cost at prices $(p, \pi')$ is linear in the deliveries: $p y - \sum_j \varphi_j \pi'_j = a w_U + b w_D$.
    - The replicating portfolio $R(w)$ of part 2 of that lemma trades only $j^*$, is collateralized, pays $w$, and costs $a w_U + b w_D$ at prices $(p, \pi)$, since it uses only the prices $p$ and $\pi_{j^*}$.

    So $(c, R(w))$ satisfies the date-$0$ and date-$1$ constraints at prices $(p, \pi)$ and lies in $B_h(p, \pi)$. Optimality of $c^h$ in the given equilibrium gives $U_h(c) \le U_h(c^h)$.

4. The state prices of the new equilibrium are again the unique solution of $p = a d_U + b d_D$ and $\pi'_{j^*} = (a + b) j^*$, so they are $a$ and $b$. ∎

Only the prices of contracts that are not traded change. The source notes that this repricing affects nothing, and step 3 writes that out. The positivity of $a$ and $b$ uses the hypotheses stated above; see the state-price lemma.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

- [Binomial no-default theorem](binomial-no-default-theorem.md)
- [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md)
- [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)
- [Positivity of binomial collateral state prices](positivity-of-binomial-collateral-state-prices.md)

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the Binomial State Pricing Corollary and its proof, p. 2208.
