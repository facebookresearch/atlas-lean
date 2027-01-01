# Shleifer-Vishny performance-based arbitrage

When arbitrageurs manage outside money that flows out after losses, a deepening of mispricing shrinks their capital exactly when opportunities are best. So, with their first investment $D_1$ and its price $p_1$ held fixed, the later price falls more than one-for-one with a further noise-trader shock, provided that they invest all their funds at the later date without closing the gap and that $aD_1<p_1$, where $a$ is the sensitivity of the fund flows to past returns.

**Setting.** An asset with fundamental value $V$ trades at dates 1 and 2 and pays $V$ at date 3. Noise traders' pessimism is $S_1>0$ at date 1 and $S_2\in\{0,S\}$ at date 2 with $S>S_1$. Arbitrageurs hold funds $F_1$, invest $D_1\in(0,F_1]$ at date 1, and in the constrained region, where their money does not close the gap, prices are $p_t=V-S_t+D_t$ with $D_t$ the amount actually invested at date $t$, which is $F_t$ at full investment. Fund flows are performance based:

$$
F_2=F_1+aD_1\Big(\frac{p_2}{p_1}-1\Big),\qquad a>1.
$$

**Theorem (Shleifer and Vishny 1997).** In the state $S_2=S$, if arbitrageurs are fully invested at date 2, $F_2<S$, and $0<aD_1<p_1$, then

$$
p_2=\frac{V-S+F_1-aD_1}{1-aD_1/p_1},\qquad \frac{\partial p_2}{\partial S}=-\frac{p_1}{p_1-aD_1}<-1.
$$

Thus a marginal increase in date-2 noise-trader pessimism lowers $p_2$ more than one-for-one. For a comparison of the two dates assume full investment at date 1 as well, $D_1=F_1$, so that $p_1=V-S_1+F_1$. Then $p_2-p_1=-(S-S_1)/(1-aD_1/p_1)$, so the price falls by more than the increase $S-S_1$ in pessimism, and $F_2<F_1$: arbitrageurs' funds shrink when mispricing is largest.

Let the mispricing deepen, that is $S_2=S$, with probability $q$, and let $S_2=0$ and $p_2=V$ otherwise. Arbitrageurs are price takers and maximize expected wealth at date 3. For given $V$, $S_1$, $S$, $F_1$ and $a$ let $\bar p_1=V-S_1+F_1$ and $\bar p_2$ be the prices at full investment $D_1=F_1$, the second one in the state $S_2=S$, and assume $S-S_1<F_1<S_1$, $S<V$, $aF_1<\bar p_1$ and $\bar p_2>V-S$. Then with the threshold

$$
q^*=\frac{V/\bar p_1-1}{V/\bar p_2-1}\in(0,1)
$$

they invest all funds at date 1 in equilibrium ($D_1=F_1$) when $q<q^*$, and hold back some funds ($0<D_1<F_1$) when $q>q^*$.

## Expansion

- Substitute the flow equation into $p_2=V-S+F_2$ and solve the linear equation for $p_2$.
- Differentiate in $S$ using $0<aD_1<p_1$ to obtain the amplification factor.
- For the date-1 choice of $D_1$, funds held at date 2 in the state $S_2=S$ grow by the factor $V/p_2$. With $p_2$ the price in that state, one more unit invested at date 1 changes expected wealth at date 3 by $a$ times $(1-q)\bigl(\frac V{p_1}-1\bigr)+q\bigl(\frac{p_2}{p_1}-1\bigr)\frac V{p_2}=\bigl(\frac V{p_1}-1\bigr)-q\bigl(\frac V{p_2}-1\bigr)$. For $p_1<V$ this is positive when $q$ is small, which gives the corner $D_1=F_1$; at $D_1<F_1$ it must vanish.
- For the threshold follow this gain and the prices as functions of the amount $D$ invested at date 1, and put $D_0=F_1-(S-S_1)>0$. For $D<D_0$ one has $p_2>p_1$ (where the formula for $p_2$ exceeds $V$, the gap closes and $p_2=V$), so the gain is positive. For $D_0\le D\le F_1$ one has $p_2=p_1-(D-D_0)/(1-aD/p_1)$, so $p_1$ rises, $p_2$ falls and the gain decreases in $D$. At $D=F_1$ it has the sign of $q^*-q$. Hence $D_1=F_1$ for $q<q^*$, and for $q>q^*$ the equilibrium is the only zero of the gain, which lies in $[D_0,F_1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [A. Shleifer, R. W. Vishny, The Limits of Arbitrage, Journal of Finance 52 (1997) 35–55](https://doi.org/10.1111/j.1540-6261.1997.tb03807.x): equations (2) and (3) for the prices, (7) and (8) and Proposition 1 for the date-1 choice, Proposition 4 for the amplification at full investment
