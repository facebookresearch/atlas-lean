# Dynamic monetary equilibria

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), with $\beta < \mu$, $0 < \alpha < 1$, $0 < \alpha\theta < 1$, $\underline\kappa > 0$ and $\varphi^n < u'(0)$, let
$\iota$, $\bar\iota$, $\varphi^m_t$, $\rho_t$ and $Z_{it}$ be as in the [stationary monetary equilibrium](stationary-monetary-equilibrium.md), and let $z_{it} = Z_{it}/(1 - \alpha)$ for $i \in \{1, 2\}$. For
$z \in [\underline\kappa D(\varphi^n), \kappa D(\kappa)]$ let $f(z)$ be the unique $\varphi \in [\kappa, \varphi^n]$ with

$$z = \frac{\kappa - \alpha\theta\varphi}{1 - \alpha\theta}D(\varphi) .$$

**Proposition 6.** (a) *Necessity.* In every deterministic [monetary equilibrium](equilibrium-of-the-payments-economy.md) in which good 1 is produced in every period, and for all $t$:

1. *Real balances.* With $\underline z = \underline\kappa D(\varphi^n)$ and $\bar z = \kappa D(\kappa)$,

    $$z_{2t} = \begin{cases}\dfrac{1}{1 + \iota}z_{2t+1} & \text{if } \bar z \le z_{2t+1},\\[1ex] \dfrac{1}{1 + \iota}\cdot\dfrac{(1 - \alpha\theta)f(z_{2t+1})}{\kappa - \alpha\theta f(z_{2t+1})}z_{2t+1} & \text{if } \underline z < z_{2t+1} < \bar z,\\[1ex] \dfrac{1 + \bar\iota}{1 + \iota}z_{2t+1} & \text{if } z_{2t+1} \le \underline z .\end{cases}$$

2. *Prices.* The relative price $\varphi^m_t$ is $\kappa$, $(\kappa - \alpha\theta f(z_{2t}))/(1 - \alpha\theta)$ or $\underline\kappa$, and the bond rate $\rho_t$ is $0$, $(f(z_{2t}) - \kappa)/(\kappa - \alpha\theta f(z_{2t}))$ or $\bar\iota$,
    in the three cases $\bar z \le z_{2t}$, $\underline z < z_{2t} < \bar z$ and $z_{2t} \le \underline z$.

3. *Consumption.* $y^m_t = D((1 + \rho_t)\varphi^m_t)$, and $z_{1t}$ is $z_{2t}/\kappa$, $y^m_t$ or $z_{2t}/\underline\kappa$ in the same three cases.
4. *Consumption bound* (Corollary 4). $D(\varphi^n) \le y^m_t$ for all $t$, with equality only if $z_{2t} \le \underline z$.

(b) *Sufficiency.* Conversely, every bounded sequence with $z_{1t}, z_{2t} > 0$ that satisfies parts 1–3, together with the production, sales and money
holdings that the source's proof assigns to each of the three cases, is a deterministic monetary equilibrium in which good 1 is produced in every
period.

*Proof.* We use the source's Lemma 5, proved in its supplementary material, which gives a monetary equilibrium by real market-clearing and
optimality conditions, with $\varphi_t = (1 + \rho_t)\varphi^m_t$, the Euler equations $Z_{2t} = \beta(1 + \rho_{t+1})Z_{2t+1}/\mu$ for agents carrying money, and the producer's
break-even condition $\kappa = R^m(\varphi^m_t, \varphi_t)$ when good 1 is produced.

- *A lower bound on the price.* If $\varphi^m_t < \underline\kappa$ with good 1 produced, then $\rho_t > 0$ (if $\rho_t = 0$, then $\varphi_t = \varphi^m_t < \underline\kappa$ and nothing is produced), so no
    money is held idle and the producers without a banker hold all money, but they store rather than sell: $Z_{1t} = 0$, a contradiction. So
    $\underline\kappa \le \varphi^m_t$.

- *Case $\rho_{t+1} = 0$.* Then $\varphi_{t+1} = \varphi^m_{t+1}$ and break-even gives $\varphi^m_{t+1} = \kappa$, so consumption is $D(\kappa)$ and $z_{1t+1} = z_{2t+1}/\kappa$. Market clearing for bonds
    is consistent if and only if $(1 - \alpha)D(\kappa) \le Z_{1t+1}$, that is, $\bar z \le z_{2t+1}$, and the Euler equation gives the first line of part 1.

- *Case $\rho_{t+1} > 0$ and $\underline\kappa < \varphi^m_{t+1}$.* Only consumers and bankers carry money, and break-even reads

    $$\alpha\theta\varphi_{t+1} + (1 - \alpha\theta)\varphi^m_{t+1} = \kappa,\qquad\text{so}\qquad \varphi^m_{t+1} = \frac{\kappa - \alpha\theta\varphi_{t+1}}{1 - \alpha\theta},\qquad \rho_{t+1} = \frac{\varphi_{t+1} - \kappa}{\kappa - \alpha\theta\varphi_{t+1}} .$$

    Hence $\varphi^m_{t+1} = \kappa/(1 + \alpha\theta\rho_{t+1})$, and $\underline\kappa < \varphi^m_{t+1}$ if and only if $\rho_{t+1} < \bar\iota$. All producers sell, so $Z_{1t+1} = (1 - \alpha)D(\varphi_{t+1})$, and
    $z_{2t+1} = \varphi^m_{t+1}z_{1t+1} = h(\varphi_{t+1})$, with

    $$h(\varphi) = \frac{\kappa - \alpha\theta\varphi}{1 - \alpha\theta}D(\varphi) .$$

    The function $h$ is strictly decreasing on $[\kappa, \varphi^n]$, from $h(\kappa) = \bar z$ to $h(\varphi^n) = \underline z$, so $\varphi_{t+1} = f(z_{2t+1})$, and the conditions $\rho_{t+1} > 0$, $\rho_{t+1} < \bar\iota$ amount to
    $\underline z < z_{2t+1} < \bar z$. The Euler equation gives the second line of part 1.

- *Case $\rho_{t+1} > 0$ and $\varphi^m_{t+1} = \underline\kappa$.* Break-even gives $\varphi_{t+1} = \varphi^n$ and $\rho_{t+1} = \bar\iota$, so $z_{1t+1} = z_{2t+1}/\underline\kappa$. Producers without a banker are
    indifferent between selling and storing, and market clearing in good 1 requires $Z_{1t+1} \le (1 - \alpha)Y_{Pt+1}$ with $\alpha Y_{Pt+1} = D(\varphi^n) - Z_{1t+1}$, which amounts
    to $z_{2t+1} \le \underline z$. The Euler equation gives the third line of part 1.

- *Conclusion of (a).* Since $\underline\kappa \le \varphi^m_{t+1}$, the three cases are exhaustive, and the relations at $t + 1$ give parts 2 and 3 at every date.
- *Part 4.* By the definition of $f$, $f(z) \le \varphi^n$ with equality only at $z = \underline z$, so in every case $(1 + \rho_t)\varphi^m_t \le \varphi^n$, with equality only if $z_{2t} \le \underline z$, and
    $D$ is decreasing.

- *Part (b).* In each case the source's proof shows that the stated values, with the assigned quantities, satisfy all of Lemma 5's conditions at
    $t + 1$ under the case's restriction on $z_{2t+1}$; Lemma 5 states no further condition. $\square$

The source states Proposition 6 as a characterization of dynamic monetary equilibria as bounded sequences satisfying these conditions, and
proves it case by case from its Lemma 5. Part (a) states the derived conditions for every such equilibrium, and part (b) the converse for bounded
sequences, as in the source. The steps are the source's, with the monotonicity of $h$ taken from its proof. Corollary 5 and the nominal prices are
not stated here.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)
- [Equilibrium of the payments economy](equilibrium-of-the-payments-economy.md)
- [Stationary monetary equilibrium](stationary-monetary-equilibrium.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>; supplementary material, Appendix C.2, Proposition 6, Corollary 4 and their proofs, equations (90)–(127) (supplement pp.13 and 15–20).
