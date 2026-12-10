# Perpetuities and Ricardian surplus policy

In the [endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md) in its frictionless form, suppose
that no money is held overnight.

1. *Ricardian policy.* Suppose that at date $t$ no new debt is sold, so that the valuation condition is $B_{t-1}/p_t = s_t$. Suppose the government sets the
    nominal surplus $S_t = p_ts_t$ independently of $p_t$. If $S_t \ne B_{t-1}$, no $p_t > 0$ satisfies the condition. If $S_t = B_{t-1}$, every $p_t > 0$ does.

2. *Perpetuities.* Suppose instead that the government issues $D_0$ perpetuities at time $0$, and that the perpetuities pay in aggregate a potentially state-contingent nominal coupon $B_t$ at each date $t$. Then the price level at each date satisfies $B_t/p_t = s_t$, and the value of the perpetuities is

    $$\frac{D_0\cdot(\text{time-}t\text{ perpetuity price})}{p_t} = \sum_{j=0}^\infty\mathbb{E}_t\Bigl(m_{t,t+j}\frac{B_{t+j}}{p_{t+j}}\Bigr) = \sum_{j=0}^\infty\mathbb{E}_t\bigl(m_{t,t+j}s_{t+j}\bigr).$$

The source states these in Sections 2.2.8 and 2.3.3. It adds that issuing new long-term debt devalues existing claims, so that the maturity structure
can affect the price path; that remark is not stated here.

## Depends on

- [Endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md)

## Proof depends on

None.

## Sources

- J. H. Cochrane, "Money as stock", *Journal of Monetary Economics* 52(3):501–528, 2005, <https://doi.org/10.1016/j.jmoneco.2004.07.004>, Section 2.2.8 and Section 2.3.3, equations (20)–(21).
