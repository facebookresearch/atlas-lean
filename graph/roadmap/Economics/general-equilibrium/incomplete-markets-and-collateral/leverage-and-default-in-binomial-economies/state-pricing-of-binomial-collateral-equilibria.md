# State pricing of binomial collateral equilibria

In a binomial two-period collateral economy, the asset and the debt contracts backed by it trade at equilibrium prices. This page asks whether those prices, and the cost of each investor's portfolio, are given by two state prices, one for each date-1 state.

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Here $d_U$ and $d_D$ are the payoffs of one unit of the asset in states $U$ and $D$ at date $1$. $J$ is the set of available debt contracts: contract $j$ promises $j$ units of consumption at date $1$ and is backed by one unit of the asset, so it delivers $\min\{j, d_s\}$ in state $s$. Then the max min contract is $j^* = d_D$. Suppose that $j^* \in J$.

For an asset holding $y \ge 0$ and contract trades $\varphi \in \mathbb{R}^J$, where $\varphi_j > 0$ sells $\varphi_j$ units of contract $j$ and $\varphi_j < 0$ buys $|\varphi_j|$ units:

- the *payoff* of the portfolio $(y, \varphi)$ is

    $$w(y, \varphi) = y\,(d_U, d_D) - \sum_{j \in J} \varphi_j\, \delta(j), \qquad \delta(j) = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr);$$

- its *cost* at prices $(p, \pi)$ is $p\,y - \sum_{j \in J} \varphi_j \pi_j$;
- it is *collateralized* if $\sum_{j \in J} \max\{0, \varphi_j\} \le y$.

Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium. Here $H$ is the set of investors, $p$ is the price of the asset and $\pi_j$ the price of contract $j$. Investor $h$ consumes $c^h = (c^h_0, c^h_U, c^h_D)$, holds $y^h$ units of the asset and trades $\varphi^h$, and has a strictly increasing utility $u_h$. Write $w^h = w(y^h, \varphi^h)$. A contract $j$ is *traded* if $\varphi^h_j \ne 0$ for some investor $h$.

**Lemma.**

1. There are unique real numbers $a, b$ with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$.
2. Every traded contract $j$ has price $\pi_j = a \min\{j, d_U\} + b \min\{j, d_D\}$.
3. Each investor's equilibrium portfolio costs $a w^h_U + b w^h_D$.

**Proof.**

1. The matrix $\begin{pmatrix} d_U & d_D \\ j^* & j^* \end{pmatrix}$ has determinant $j^*(d_U - d_D) > 0$. So the system has the unique solution

    $$a = \frac{p - \pi_{j^*}}{d_U - d_D}, \qquad b = \frac{\pi_{j^*}}{j^*} - a.$$

    *Replicating portfolio.* For $w$ with $w_U \ge w_D \ge 0$, let $R(w) = (\hat y, \hat\varphi)$ with

    $$\hat y = \frac{w_U - w_D}{d_U - d_D} \ge 0, \qquad \hat\varphi_{j^*} = \hat y - \frac{w_D}{j^*}, \qquad \hat\varphi_j = 0 \text{ for } j \ne j^*.$$

    - It is collateralized, since $\hat\varphi_{j^*} \le \hat y$.
    - Its payoff is $w$, since $\hat y d_D - \hat\varphi_{j^*} j^* = w_D$ and $\hat y d_U - \hat\varphi_{j^*} j^* = \hat y (d_U - d_D) + w_D = w_U$.
    - Its cost is $a w_U + b w_D$: indeed

        $$p \hat y - \hat\varphi_{j^*} \pi_{j^*} = \hat y\,\bigl(p - (a + b) j^*\bigr) + (a + b) w_D,$$

        and $p - (a + b) j^* = a (d_U - d_D)$.

2. For $j = j^*$ this is the definition of $a$ and $b$. Let $j \ne j^*$ be traded, $v = \delta(j)$ and $P_j = a v_U + b v_D$. Since $\sum_h \varphi^h_j = 0$, some investor sells $j$ and some investor buys it. The argument repeatedly replaces part of an investor's portfolio by a replicating portfolio with the same payoff. If the replacement were strictly cheaper, the investor could keep every date-$1$ consumption and raise $c_0$ by the saving. That is strictly better because $u_h$ is strictly increasing, which contradicts optimality.

    - *Upper bound.* Let $h$ buy $t = -\varphi^h_j > 0$ units of $j$. Replace these purchases by $R(t v)$: the asset holding becomes $y^h + \hat y$, the trade in $j$ becomes $0$, and the trade in $j^*$ becomes $\varphi^h_{j^*} + \hat\varphi_{j^*}$.
        - The new portfolio is collateralized, since dropping a purchase does not raise the number of contracts sold and $\max\{0, \cdot\}$ is subadditive.
        - Its payoff is unchanged.
        - Its cost changes by $t (P_j - \pi_j)$.

        Hence $\pi_j \le P_j$.

    - *Lower bound.* Let $h$ sell $t = \varphi^h_j > 0$ units of $j$. Since $\sigma^h = \sum_j \max\{0, \varphi^h_j\} \le y^h$, the investor holds at least $t$ units of the asset. Holding $t$ units of the asset while selling the $t$ contracts pays $t\,\bigl((d_U, d_D) - v\bigr)$, which lies in the payoff cone by [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md), at the net cost $t (p - \pi_j)$. Replace this bundle by $R\bigl(t ((d_U, d_D) - v)\bigr)$:
        - The new portfolio is collateralized: the asset holding falls by $t$, the contracts sold fall by $t$, and $\hat\varphi_{j^*} \le \hat y$.
        - Its payoff is unchanged.
        - The replacement costs $t\,\bigl(a (d_U - v_U) + b (d_D - v_D)\bigr) = t\,(p - P_j)$.

        Hence $p - \pi_j \le p - P_j$, that is, $\pi_j \ge P_j$.

    So $\pi_j = P_j$.

3. Every $j$ with $\varphi^h_j \ne 0$ is traded, so by part 2, writing $v(j) = \delta(j)$,

    $$p y^h - \sum_j \varphi^h_j \pi_j = a \Bigl(y^h d_U - \sum_j \varphi^h_j v_U(j)\Bigr) + b \Bigl(y^h d_D - \sum_j \varphi^h_j v_D(j)\Bigr) = a w^h_U + b w^h_D.$$

    ∎

Parts 1 and 2 are the source's State Pricing Lemma, step 2 of its proof of the Binomial No-Default Theorem. Part 2 combines the source's three cases into one replication argument.

The source's optimization arguments use that more consumption in a state is strictly better. For parts 2 and 3, this comes from the strictly increasing utilities of the model.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

- [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md)

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, step 2 (State Pricing Lemma), pp. 2204–2206.
