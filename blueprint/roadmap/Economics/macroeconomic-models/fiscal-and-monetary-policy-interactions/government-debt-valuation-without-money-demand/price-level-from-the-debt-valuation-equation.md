# Price level from the debt valuation equation

In the [endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md) in its frictionless
form, consider an equilibrium and a date and state at which the nominal liabilities carried in are positive, $B_{t-1} + M_{t-1} > 0$, and the
present value of surpluses $S_t = \sum_{j\ge0}\mathbb{E}_t(m_{t,t+j}\,s_{t+j})$, with $m_{t,t+j} = \beta^ju'(e_{t+j})/u'(e_t)$, is finite and positive. Then

$$p_t = \frac{B_{t-1} + M_{t-1}}{S_t} ,$$

so the price level there is positive and is determined by the government's nominal liabilities and the endowment and surplus processes.

In particular, if the endowment is constant, $e_t = e > 0$, and the government keeps $B^s_t = B > 0$, $M^s_t = 0$ and $s_t = s > 0$ constant, with initial stocks $B_{-1} = B$ and $M_{-1} = 0$, then in every
equilibrium $m_{t,t+j} = \beta^j$, the price level is constant, $p_t = (1 - \beta)B/s$, and the bond price is $Q_t = \beta < 1$.

*Proof.* By the [characterization of equilibrium](equilibrium-of-the-frictionless-economy.md), $m_{t,t+j} = \beta^ju'(e_{t+j})/u'(e_t)$ and
$(B_{t-1} + M_{t-1})/p_t = S_t$; with $S_t > 0$ this gives the formula, and $p_t > 0$. In the example $m_{t,t+j} = \beta^j$, $S_t = s/(1 - \beta)$ and
$B_{t-1} + M_{t-1} = B$ by market clearing and the initial stocks, so $p_t = (1 - \beta)B/s$ at every date, and
$Q_t = p_t\mathbb{E}_t(m_{t,t+1}/p_{t+1}) = \beta$. $\square$

## Depends on

- [Endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md)
- [Equilibrium of the frictionless economy](equilibrium-of-the-frictionless-economy.md)

## Proof depends on

- [Equilibrium of the frictionless economy](equilibrium-of-the-frictionless-economy.md)

## Sources

- J. H. Cochrane, "Money as stock", *Journal of Monetary Economics* 52(3):501–528, 2005, <https://doi.org/10.1016/j.jmoneco.2004.07.004>, Section 2.2.7: the constant-endowment example and the uniqueness statement after it.
