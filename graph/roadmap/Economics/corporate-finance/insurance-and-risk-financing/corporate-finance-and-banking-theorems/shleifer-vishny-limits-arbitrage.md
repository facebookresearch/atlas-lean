# Shleifer-Vishny performance-based arbitrage

When arbitrageurs manage outside money that flows out after losses, a deepening of mispricing shrinks their capital exactly when opportunities are best, so prices fall more than one-for-one with the noise-trader shock.

**Setting.** An asset with fundamental value $V$ trades at dates 1 and 2 and pays $V$ at date 3. Noise traders' pessimism is $S_1>0$ at date 1 and $S_2\in\{0,S\}$ at date 2 with $S>S_1$. Arbitrageurs hold funds $F_1$, invest $D_1\in(0,F_1]$ at date 1, and prices are $p_t=V-S_t+F_t$ while their funds do not close the gap. Fund flows are performance based:

$$
F_2=F_1+aD_1\Big(\frac{p_2}{p_1}-1\Big),\qquad a>1.
$$

**Theorem (Shleifer and Vishny 1997).** In the state $S_2=S$, if arbitrageurs are fully invested at date 2, $F_2<S$, and $0<aD_1<p_1$, then

$$
p_2=\frac{V-S+F_1-aD_1}{1-aD_1/p_1},\qquad \frac{\partial p_2}{\partial S}=-\frac{p_1}{p_1-aD_1}<-1.
$$

Thus the price falls by more than the increase in noise-trader pessimism, and arbitrageurs' funds shrink precisely when mispricing is largest. When the probability of deepening mispricing is small enough, arbitrageurs invest all funds at date 1 ($D_1=F_1$).

## Expansion

- Substitute the flow equation into $p_2=V-S+F_2$ and solve the linear equation for $p_2$.
- Differentiate in $S$ using $0<aD_1<p_1$ to obtain the amplification factor.
- Solve the arbitrageurs' date-1 portfolio problem and show the corner $D_1=F_1$ when the deepening probability is below a threshold.

## Depends on

None.

## Proof depends on

None.

## Sources

- [A. Shleifer, R. W. Vishny, The Limits of Arbitrage, Journal of Finance 52 (1997) 35–55](https://doi.org/10.1111/j.1540-6261.1997.tb03807.x)
