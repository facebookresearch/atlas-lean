# Simple forward LIBOR rate

The simple forward LIBOR rate for an accrual period $[T,T+\delta]$ is the simply compounded rate fixed today, implied by two zero-coupon bond prices, at which a forward rate agreement on that period has zero value.

**Setting.** Let $P(t,U)>0$ denote zero-coupon bond prices for $0\le t\le U$, with $P(U,U)=1$. Fix a reset date $T>0$ and an accrual length $\delta>0$.

**Definition (Simple forward LIBOR rate).** For $0\le t\le T$,

$$
L(t;T,T+\delta)=\frac{1}{\delta}\left(\frac{P(t,T)}{P(t,T+\delta)}-1\right).
$$

At $t=T$ it is the spot LIBOR rate $L(T;T,T+\delta)=\delta^{-1}\big(P(T,T+\delta)^{-1}-1\big)$.

**Conventions.** Equivalently $1+\delta L(t;T,T+\delta)=P(t,T)/P(t,T+\delta)$. A forward rate agreement paying $\delta\,(L(T;T,T+\delta)-K)$ at $T+\delta$ has time-$t$ value $\delta P(t,T+\delta)\big(L(t;T,T+\delta)-K\big)$, so the forward rate is its zero-value strike. For a tenor structure $T_0<T_1<\dots<T_N$ with $\delta_i=T_{i+1}-T_i>0$ one writes $L_i(t)=L(t;T_i,T_{i+1})$. The rate is positive exactly when $P(t,T)>P(t,T+\delta)$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- Market-model usage of forward LIBOR rates: [A. Brace, D. Gatarek and M. Musiela, The market model of interest rate dynamics, Mathematical Finance 7 (1997), 127-155](https://doi.org/10.1111/1467-9965.00028).
- Related record on zero-coupon bond prices from which the rate is built: [O. Vasicek, An equilibrium characterization of the term structure, Journal of Financial Economics 5 (1977), 177-188](https://doi.org/10.1016/0304-405x(77)90016-2).
