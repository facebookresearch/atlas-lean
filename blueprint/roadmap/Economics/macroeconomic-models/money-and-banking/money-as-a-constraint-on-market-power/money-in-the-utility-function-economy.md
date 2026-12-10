# Money-in-the-utility-function economy

This page records the reduced-form monetary economy of the source's Section 7.3.

**Goods and technologies.** Time is discrete with an infinite horizon, and a unit measure of identical infinitely lived agents consume two
nonstorable final goods, 1 and 2, and supply two kinds of labor, 1 and 2. One unit of labor 2 produces one unit of good 2. A competitive firm
turns intermediate goods $i \in [0, 1]$ into good 1 with the technology

$$y_{1t} = \Bigl(\int_0^1y_t(i)^{\frac{\varepsilon-1}{\varepsilon}}di\Bigr)^{\frac{\varepsilon}{\varepsilon-1}},\qquad \varepsilon \in (1, \infty),$$

and each intermediate good $i$ is produced one for one from labor 1 by a monopolistically competitive firm.

**Agents** (equations (31) and (34)). An agent chooses $\{c_{1t}, c_{2t}, h_{1t}, h_{2t}, m_{t+1}\}$ with $m_{t+1} \ge 0$ to maximize

$$\sum_{t\ge0}\beta^t\Bigl[u(c_{1t}) + v(c_{2t}) + A\,\ell\Bigl(\frac{m_t}{P_{1t}}\Bigr) - Bh_{1t} - h_{2t}\Bigr]$$

subject to

$$P_{1t}c_{1t} + P_{2t}c_{2t} + m_{t+1} = w_{1t}h_{1t} + P_{2t}h_{2t} + m_t + \Pi_{1t} + T_t,$$

where $P_{jt}$ are the prices of the final goods, $w_{1t}$ the wage of labor 1, $\Pi_{1t}$ the profits of the intermediate firms, and $T_t = M_{t+1} - M_t$ lump-sum transfers, with
$M_{t+1} = \mu M_t$. Here $\beta \in (0, 1)$, $u$ and $v$ are as in the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), $A, B > 0$, and
$\ell : \mathbb R_+ \to \mathbb R_+$ has $\ell'' \le 0 \le \ell'$.

**Firms** (equations (32)–(33)). The final-good firm maximizes $P_{1t}y_{1t} - \int_0^1p_t(i)y_t(i)\,di$, giving demands $Y_t(p_t(i))$, and the producer of intermediate good $i$
maximizes $p_t(i)Y_t(p_t(i)) - w_{1t}h_t(i)$ subject to $Y_t(p_t(i)) \le h_t(i)$.

**Equilibrium objects.** A monetary equilibrium is summarized by the consumption, labor supply, output and real balances
$(c_{jt}, h_{jt}, y_{jt}, \mathcal Z_{jt})$ for $j \in \{1, 2\}$, together with $\phi_t$ and $\pi_t$, where $\phi_t = P_{1t}/P_{2t}$, $\pi_t = \Pi_{1t}/P_{2t}$ and
$\mathcal Z_{jt} = M_t/P_{jt}$. It is stationary if these are constant in $t$.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 7.3, equations (30)–(34) (pp.1199–1200).
