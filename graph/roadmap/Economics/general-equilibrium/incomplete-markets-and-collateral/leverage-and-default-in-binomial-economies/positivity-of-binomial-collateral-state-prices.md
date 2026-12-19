# Positivity of binomial collateral state prices

In a binomial two-period collateral economy, the equilibrium prices of the asset and of its debt contracts are given by two state prices, one for each date-1 state. This page asks when both state prices are strictly positive.

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Here $d_U$ and $d_D$ are the payoffs of one unit of the asset in states $U$ and $D$ at date $1$. $J$ is the set of available debt contracts: contract $j$ promises $j$ units of consumption at date $1$ and is backed by one unit of the asset, so it delivers $\min\{j, d_s\}$ in state $s$. Then the max min contract is $j^* = d_D$. Suppose that $j^* \in J$.

Each investor $h \in H$ has utility $U_h(c_0, c_U, c_D) = u_h(c_0) + \beta_h \bigl(\gamma^h_U u_h(c_U) + \gamma^h_D u_h(c_D)\bigr)$. Here $u_h$ is strictly increasing, $\beta_h$ is the investor's discount factor and $\gamma^h_s$ is the investor's probability of state $s$. Investor $h$'s endowment of the asset at date $0$ is $y^h_{0*}$.

For an asset holding $y \ge 0$ and contract trades $\varphi \in \mathbb{R}^J$, where $\varphi_j > 0$ sells $\varphi_j$ units of contract $j$ and $\varphi_j < 0$ buys $|\varphi_j|$ units:

- the *payoff* of the portfolio $(y, \varphi)$ is

    $$w(y, \varphi) = y\,(d_U, d_D) - \sum_{j \in J} \varphi_j\, \delta(j), \qquad \delta(j) = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr);$$

- its *cost* at prices $(p, \pi)$ is $p\,y - \sum_{j \in J} \varphi_j \pi_j$;
- it is *collateralized* if $\sum_{j \in J} \max\{0, \varphi_j\} \le y$.

Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium. Here $p$ is the price of the asset and $\pi_j$ the price of contract $j$. Investor $h$ consumes $c^h = (c^h_0, c^h_U, c^h_D)$, holds $y^h$ units of the asset and trades $\varphi^h$. Write $w^h = w(y^h, \varphi^h)$. Let $a, b$ be the unique real numbers with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$ ([State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)).

**Theorem.** If $\beta_h \gamma^h_U > 0$ and $\beta_h \gamma^h_D > 0$ for every investor $h$, then $a > 0$. If moreover $\sum_{h \in H} y^h_{0*} > 0$, then also $b > 0$.

**Proof.** Suppose $a \le 0$. Let an investor $h$ buy one more unit of the asset and sell one more unit of $j^*$ against it.

- The portfolio stays collateralized.
- The date-$0$ cost changes by $p - \pi_{j^*} = a (d_U - d_D) \le 0$.
- The payoff rises by $(d_U - d_D, 0)$.
- Keeping $c_0$ and $c_D$ and raising $c_U$ by $d_U - d_D$ is affordable and raises $U_h$ by

    $$\beta_h \gamma^h_U \bigl(u_h(c^h_U + d_U - d_D) - u_h(c^h_U)\bigr) > 0.$$

This contradicts optimality, so $a > 0$.

Now suppose also $\sum_h y^h_{0*} > 0$ and $b \le 0$. By market clearing, $\sum_h y^h = \sum_h y^h_{0*}$ and $\sum_h \varphi^h_j = 0$, so $\sum_h w^h = \bigl(\sum_h y^h_{0*}\bigr)(d_U, d_D)$. Hence some investor $h$ has $w^h_U > w^h_D$, and $w^h_D \ge 0$ by [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md). Let $h$ instead hold no asset and buy $w^h_U / j^*$ units of $j^*$.

- This portfolio is collateralized.
- It pays $(w^h_U, w^h_U)$.
- It costs $(a + b)\, w^h_U \le a w^h_U + b w^h_D$, the old cost by [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md).
- Keeping $c_0$ and $c_U$ and raising $c_D$ by $w^h_U - w^h_D > 0$ is affordable and raises $U_h$, since $\beta_h \gamma^h_D > 0$.

This contradicts optimality, so $b > 0$. ∎

This is the positivity argument from the proof of the source's Binomial State Pricing Corollary. The source's optimization arguments use that more consumption in a state is strictly better, which here needs positive weights $\beta_h \gamma^h_s$. Its argument for $b > 0$ needs an investor whose portfolio pays strictly more in state $U$ than in $D$, and such an investor exists when the total asset endowment is positive. The source states neither condition, so this page assumes both.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)
- [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)

## Proof depends on

- [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md)
- [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: the proof of the Binomial State Pricing Corollary (positivity of the state prices), p. 2208.
