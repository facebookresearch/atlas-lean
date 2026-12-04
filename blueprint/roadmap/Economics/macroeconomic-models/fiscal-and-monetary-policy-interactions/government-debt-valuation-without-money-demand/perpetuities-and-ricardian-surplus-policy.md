# Perpetuities and Ricardian surplus policy

In the [endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md) in its frictionless form, suppose
that no money is held overnight.

1. *Ricardian policy.* Suppose that at date $t$ no new debt is sold, so that the valuation condition is $B_{t-1}/p_t = s_t$. Suppose the government sets the
    nominal surplus $S_t = p_ts_t$ independently of $p_t$. If $S_t \ne B_{t-1}$, no $p_t > 0$ satisfies the condition. If $S_t = B_{t-1}$, every $p_t > 0$ does.

2. *Perpetuities.* Suppose instead that the government issues $D_0$ perpetuities at date $0$ and no other debt, and that they pay the aggregate
    nominal coupon $B_t$ at each date $t \ge 1$. Then the price level satisfies $B_t/p_t = s_t$ at each date $t \ge 1$. If the present values converge, the real value of the
    perpetuities is

    $$\frac{D_0\cdot(\text{date-}t\text{ perpetuity price})}{p_t} = \mathbb{E}_t\sum_{j\ge1}m_{t,t+j}\frac{B_{t+j}}{p_{t+j}} = \mathbb{E}_t\sum_{j\ge1}m_{t,t+j}s_{t+j} .$$

*Proof.* Part 1: the condition reads $B_{t-1} = S_t$, which does not involve $p_t$.

Part 2: at each date $t \ge 1$ no bonds are bought or sold and no money is held, so the budget constraint with $c_t = e_t$ gives $B_t = p_ts_t$. The
perpetuity's price is the present value of its remaining coupons under the stochastic discount factor. Substituting $B_{t+j}/p_{t+j} = s_{t+j}$ gives the second
equality. $\square$

The source states these in Sections 2.2.8 and 2.3.3, with the perpetuity sum starting at $j = 0$ in its notation. It adds that issuing new long-term debt
devalues existing claims, so that the maturity structure can affect the price path; that remark is not stated here. The proofs are this page's own.

## Depends on

- [Endowment economy with intraday money and nominal debt](endowment-economy-with-intraday-money-and-nominal-debt.md)

## Proof depends on

None.

## Sources

- J. H. Cochrane, "Money as stock", *Journal of Monetary Economics* 52(3):501–528, 2005, <https://doi.org/10.1016/j.jmoneco.2004.07.004>, Section 2.2.8 and Section 2.3.3, equations (20)–(21).
