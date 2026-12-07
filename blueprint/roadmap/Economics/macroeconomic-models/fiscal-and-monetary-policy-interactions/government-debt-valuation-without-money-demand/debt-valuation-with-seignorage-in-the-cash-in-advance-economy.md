# Debt valuation with seignorage in the cash-in-advance economy

In the [endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md) in its cash-in-advance form,
consider an equilibrium, so that $c_t = e_t$. Write $1 + r^f_t = 1/Q_t$. Then:

1. $m_{t,t+j} = \beta^ju'(e_{t+j})/u'(e_t)$, and

    $$Q_t = \beta\,\mathbb{E}_t\Bigl[\frac{u'(e_{t+1})}{u'(e_t)}\cdot\frac{p_t}{p_{t+1}}\Bigr].$$

2. Suppose that

    $$\lim_{T\to\infty}\mathbb{E}_t\Bigl(m_{t,T}\frac{B_{T-1} + M_{T-1}}{p_T}\Bigr) = 0$$

    and that the sums below converge. Then

    $$\frac{B_{t-1} + M_{t-1}}{p_t} = \sum_{j\ge0}\mathbb{E}_t\Bigl[m_{t,t+j}\Bigl(s_{t+j} + \frac{r^f_{t+j}}{1 + r^f_{t+j}}\cdot\frac{M_{t+j}}{p_{t+j}}\Bigr)\Bigr],$$

    and equivalently

    $$\frac{B_{t-1}}{p_t} = \sum_{j\ge0}\mathbb{E}_t\Bigl[m_{t,t+j}\Bigl(s_{t+j} + \frac{M_{t+j} - M_{t+j-1}}{p_{t+j}}\Bigr)\Bigr].$$

*Proof.* Part 1 is the household's first-order condition for contingent claims with $c = e$, together with $Q_t = p_t\mathbb{E}_t(m_{t,t+1}/p_{t+1})$.

For part 2, write $W_t = (B_{t-1} + M_{t-1})/p_t$.

- *One period.* With $c_t = e_t$ the budget constraint gives $W_t = s_t + M_t/p_t + Q_tB_t/p_t$, and $Q_tB_t/p_t = \mathbb{E}_t(m_{t,t+1}B_t/p_{t+1})$. Adding and subtracting
    $\mathbb{E}_t(m_{t,t+1}M_t/p_{t+1}) = Q_tM_t/p_t$ gives

    $$W_t = s_t + (1 - Q_t)\frac{M_t}{p_t} + \mathbb{E}_t(m_{t,t+1}W_{t+1}).$$

- *Iterating.* Iterate with the law of iterated expectations and $m_{t,t+j}m_{t+j,t+j+1} = m_{t,t+j+1}$; the limit condition removes the remainder. Since
    $1 - Q = r^f/(1 + r^f)$, this is the first form.

- *Second form.* Split the money term. For $j \ge 1$,

    $$\mathbb{E}_t\Bigl(m_{t,t+j}\frac{M_{t+j-1}}{p_{t+j}}\Bigr) = \mathbb{E}_t\Bigl(m_{t,t+j-1}Q_{t+j-1}\frac{M_{t+j-1}}{p_{t+j-1}}\Bigr).$$

    So the sum of the terms $(M_{t+j} - M_{t+j-1})/p_{t+j}$ equals the sum of the terms
    $(1 - Q_{t+j})M_{t+j}/p_{t+j}$ minus $M_{t-1}/p_t$. $\square$

In the source, equilibria with $Q_t < 1$ also have a binding cash constraint, $M_tv = p_te_t$. Together with either form of the valuation equation, this
determines the price level. That household argument uses the source's overnight-cash constraint and is taken from the source as given. The first
form counts seignorage as the interest saved on money; the second counts it as it is issued. The proof is this page's own.

## Depends on

- [Endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- J. H. Cochrane, "Money as stock", *Journal of Monetary Economics* 52(3):501–528, 2005, <https://doi.org/10.1016/j.jmoneco.2004.07.004>, Section 2.2.5, equations (12)–(16).
