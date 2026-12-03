# State prices of a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Then the max min contract is $j^* = d_D$; suppose that $j^* \in J$.

For an asset holding $y \ge 0$ and contract trades $\varphi \in \mathbb{R}^J$:

- the *payoff* of the portfolio $(y, \varphi)$ is

    $$w(y, \varphi) = y\,(d_U, d_D) - \sum_{j \in J} \varphi_j\, \delta(j), \qquad \delta(j) = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr);$$

- its *cost* at prices $(p, \pi)$ is $p\,y - \sum_{j \in J} \varphi_j \pi_j$;
- it is *collateralized* if $\sum_{j \in J} \max\{0, \varphi_j\} \le y$.

Let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium, and write $w^h = w(y^h, \varphi^h)$. A contract $j$ is *traded* if $\varphi^h_j \ne 0$ for some investor $h$.

**Theorem.**

1. *Payoff cone.* Every collateralized portfolio has a payoff $w$ with $w_U \ge w_D \ge 0$. Equivalently, $w$ lies in the cone spanned by $(d_U - j^*, 0)$ and $(j^*, j^*)$.
2. There are unique real numbers $a, b$ with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b)\, j^*$.
3. Every traded contract $j$ has price $\pi_j = a \min\{j, d_U\} + b \min\{j, d_D\}$.
4. Each investor's equilibrium portfolio costs $a w^h_U + b w^h_D$.
5. If $\beta_h \gamma^h_U > 0$ and $\beta_h \gamma^h_D > 0$ for every investor $h$, then $a > 0$. If moreover $\sum_{h \in H} y^h_{0*} > 0$, then also $b > 0$.

**Proof.**

1. Let $\sigma = \sum_j \max\{0, \varphi_j\} \le y$. Then

    $$w(y, \varphi) = (y - \sigma)\,(d_U, d_D) + \sum_{\varphi_j > 0} \varphi_j \bigl((d_U, d_D) - \delta(j)\bigr) + \sum_{\varphi_j < 0} |\varphi_j|\, \delta(j).$$

    Each of the three kinds of vectors has first coordinate at least its second, and second coordinate nonnegative:

    - The vector $(d_U, d_D)$: immediate.
    - The vector $\delta(j)$: immediate.
    - The vector $(d_U, d_D) - \delta(j)$: it equals $(d_U - j, d_D - j)$ if $j \le d_D$, $(d_U - j, 0)$ if $d_D < j \le d_U$, and $(0, 0)$ if $j > d_U$.

    Nonnegative combinations keep both properties. The cone spanned by $(d_U - j^*, 0)$ and $(j^*, j^*)$ is exactly $\{w : w_U \ge w_D \ge 0\}$.

2. The matrix $\begin{pmatrix} d_U & d_D \\ j^* & j^* \end{pmatrix}$ has determinant $j^*(d_U - d_D) > 0$. So the system has the unique solution

    $$a = \frac{p - \pi_{j^*}}{d_U - d_D}, \qquad b = \frac{\pi_{j^*}}{j^*} - a.$$

    *Replicating portfolio.* For $w$ with $w_U \ge w_D \ge 0$, let $R(w) = (\hat y, \hat\varphi)$ with

    $$\hat y = \frac{w_U - w_D}{d_U - d_D} \ge 0, \qquad \hat\varphi_{j^*} = \hat y - \frac{w_D}{j^*}, \qquad \hat\varphi_j = 0 \text{ for } j \ne j^*.$$

    - It is collateralized, since $\hat\varphi_{j^*} \le \hat y$.
    - Its payoff is $w$, since $\hat y d_D - \hat\varphi_{j^*} j^* = w_D$ and $\hat y d_U - \hat\varphi_{j^*} j^* = \hat y (d_U - d_D) + w_D = w_U$.
    - Its cost is $a w_U + b w_D$: indeed

        $$p \hat y - \hat\varphi_{j^*} \pi_{j^*} = \hat y\,\bigl(p - (a + b) j^*\bigr) + (a + b) w_D,$$

        and $p - (a + b) j^* = a (d_U - d_D)$.

3. For $j = j^*$ this is the definition of $a$ and $b$. Let $j \ne j^*$ be traded, $v = \delta(j)$ and $P_j = a v_U + b v_D$. Since $\sum_h \varphi^h_j = 0$, some investor sells $j$ and some investor buys it. The argument repeatedly replaces part of an investor's portfolio by a replicating portfolio with the same payoff. If the replacement were strictly cheaper, the investor could keep every date-$1$ consumption and raise $c_0$ by the saving. That is strictly better because $u_h$ is strictly increasing, which contradicts optimality.

    - *Upper bound.* Let $h$ buy $t = -\varphi^h_j > 0$ units of $j$. Replace these purchases by $R(t v)$: the asset holding becomes $y^h + \hat y$, the trade in $j$ becomes $0$, and the trade in $j^*$ becomes $\varphi^h_{j^*} + \hat\varphi_{j^*}$.
        - The new portfolio is collateralized, since dropping a purchase does not raise the number of contracts sold and $\max\{0, \cdot\}$ is subadditive.
        - Its payoff is unchanged.
        - Its cost changes by $t (P_j - \pi_j)$.

        Hence $\pi_j \le P_j$.

    - *Lower bound.* Let $h$ sell $t = \varphi^h_j > 0$ units of $j$. Since $\sigma^h \le y^h$, the investor holds at least $t$ units of the asset. Holding $t$ units of the asset while selling the $t$ contracts pays $t\,\bigl((d_U, d_D) - v\bigr)$, which lies in the payoff cone by part 1, at the net cost $t (p - \pi_j)$. Replace this bundle by $R\bigl(t ((d_U, d_D) - v)\bigr)$:
        - The new portfolio is collateralized: the asset holding falls by $t$, the contracts sold fall by $t$, and $\hat\varphi_{j^*} \le \hat y$.
        - Its payoff is unchanged.
        - The replacement costs $t\,\bigl(a (d_U - v_U) + b (d_D - v_D)\bigr) = t\,(p - P_j)$.

        Hence $p - \pi_j \le p - P_j$, that is, $\pi_j \ge P_j$.

    So $\pi_j = P_j$.

4. Every $j$ with $\varphi^h_j \ne 0$ is traded, so by part 3

    $$p y^h - \sum_j \varphi^h_j \pi_j = a \Bigl(y^h d_U - \sum_j \varphi^h_j v_U(j)\Bigr) + b \Bigl(y^h d_D - \sum_j \varphi^h_j v_D(j)\Bigr) = a w^h_U + b w^h_D.$$

5. Suppose $a \le 0$. Let an investor $h$ buy one more unit of the asset and sell one more unit of $j^*$ against it.
    - The portfolio stays collateralized.
    - The date-$0$ cost changes by $p - \pi_{j^*} = a (d_U - d_D) \le 0$.
    - The payoff rises by $(d_U - d_D, 0)$.
    - Keeping $c_0$ and $c_D$ and raising $c_U$ by $d_U - d_D$ is affordable and raises $U_h$ by

        $$\beta_h \gamma^h_U \bigl(u_h(c^h_U + d_U - d_D) - u_h(c^h_U)\bigr) > 0.$$

    This contradicts optimality, so $a > 0$.

    Now suppose also $\sum_h y^h_{0*} > 0$ and $b \le 0$. By market clearing, $\sum_h y^h = \sum_h y^h_{0*}$ and $\sum_h \varphi^h_j = 0$, so $\sum_h w^h = \bigl(\sum_h y^h_{0*}\bigr)(d_U, d_D)$. Hence some investor $h$ has $w^h_U > w^h_D$, and $w^h_D \ge 0$ by part 1. Let $h$ instead hold no asset and buy $w^h_U / j^*$ units of $j^*$.

    - This portfolio is collateralized.
    - It pays $(w^h_U, w^h_U)$.
    - It costs $(a + b)\, w^h_U \le a w^h_U + b w^h_D$, the old cost by part 4.
    - Keeping $c_0$ and $c_U$ and raising $c_D$ by $w^h_U - w^h_D > 0$ is affordable and raises $U_h$, since $\beta_h \gamma^h_D > 0$.

    This contradicts optimality, so $b > 0$. ∎

Parts 1–3 are the source's Payoff Cone and State Pricing Lemmas, steps 1 and 2 of its proof of the Binomial No-Default Theorem. Part 3 combines the source's three cases into one replication argument. Part 5 is the positivity argument from the proof of the source's Binomial State Pricing Corollary.

The source's optimization arguments use that more consumption in a state is strictly better. For parts 3–4 this comes from the strictly increasing utilities of the model. Part 5 also needs positive weights $\beta_h \gamma^h_s$. Its argument for $b > 0$ needs an investor whose portfolio pays strictly more in state $U$ than in $D$, which exists when the total asset endowment is positive. The source states neither condition, so this page assumes both.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1 (Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial State Pricing Corollary (positivity of the state prices), p. 2208.
