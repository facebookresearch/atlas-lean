# Endowment economy with intraday money and nominal debt

Identical households maximize $\mathbb{E}_0\sum_t\beta^tu(c_t)$ with $u' > 0$ and $u'' < 0$, receive a nonstorable endowment $e_t$ they cannot consume
themselves, and enter period $t$ with money $M_{t-1}$ and one-period nominal discount bonds of face value $B_{t-1}$. In the asset market they
redeem bonds, pay real lump-sum taxes $s_t$ (the government's real primary surplus) at price level $p_t$, buy new bonds $B_t$ at price $Q_t$
and leave with money $M^d_t$; goods are bought with money subject to $p_tc_t \le M^d_tv$, where $v > 0$ is velocity, the number of times money turns over within the day. Contingent claims are priced by a stochastic discount
factor $m_{t,t+j}$, so $Q_t = p_t\mathbb{E}_t(m_{t,t+1}/p_{t+1})$. Households may not issue money, $M_t \ge 0$, and face
$B_{t-1} + M_{t-1} + p_t(e_t - c_t) = Q_tB_t + M_t + p_ts_t$ with $\lim_{T\to\infty}\mathbb{E}_t(m_{t,T}B_{T-1}/p_T) = 0$. In the *cash-in-advance*
form the household must hold overnight the money left over from shopping and the cash earned from sales, $M_t = M^d_t + p_t(e_t - c_t)$. In
the *frictionless* form the securities market reopens at the end of the day, so cash from sales need not be held overnight and this constraint is
absent. An *equilibrium* is a set of initial stocks and sequences of quantities $\{c_t, M^d_t, M_t, B_t, s_t\}$ and prices $\{m_{0,t}, p_t\}$ such
that households optimize given prices and the government's state-contingent sequences $\{B^s_t, M^s_t, s_t\}$ (in the cash-in-advance form also
subject to $M_t = M^d_t + p_t(e_t - c_t)$), and markets clear: $c_t = e_t$, $M_t = M^s_t$, $B_t = B^s_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. Cochrane, "Money as stock", *Journal of Monetary Economics* 52(3):501–528, 2005, <https://doi.org/10.1016/j.jmoneco.2004.07.004>, Section 2.2: equations (5)–(10) and the definition of equilibrium (Section 2.2.4).
