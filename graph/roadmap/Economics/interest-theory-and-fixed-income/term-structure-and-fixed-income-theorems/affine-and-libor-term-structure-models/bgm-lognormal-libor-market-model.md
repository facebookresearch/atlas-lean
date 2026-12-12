# Brace-Gatarek-Musiela lognormal LIBOR market model

There is an arbitrage-free term-structure model in which every forward LIBOR rate is lognormal under its own forward measure, so each caplet is priced exactly by the Black formula.

**Setting.** Fix a tenor structure $T_0<T_1<\dots<T_N$ with $\delta_i=T_{i+1}-T_i>0$, initial forward rates $L_i(0)>0$, and bounded measurable deterministic volatilities $\gamma_i:[0,T_i]\to\mathbb{R}^d$, for $i=0,\dots,N-1$.

**Theorem (Brace, Gatarek and Musiela 1997).** There is a filtered probability space with positive bond prices $P(t,T_j)$ and measures $\mathbb{Q}^{j}$ (numeraire $P(\cdot,T_j)$) making all bond prices in units of $P(\cdot,T_j)$ martingales, such that $L_i(t)=L(t;T_i,T_{i+1})$ satisfies

$$
\mathrm{d}L_i(t)=L_i(t)\,\gamma_i(t)\cdot\mathrm{d}W^{i+1}_t,\qquad 0\le t\le T_i,
$$

with $W^{i+1}$ a $\mathbb{Q}^{i+1}$-Brownian motion. Under the terminal measure $\mathbb{Q}^N$ the drifts are $-L_i\gamma_i\cdot\sum_{j=i+1}^{N-1}\frac{\delta_jL_j}{1+\delta_jL_j}\gamma_j$. For a strike $K>0$ and $v_i^2=\int_0^{T_i}|\gamma_i(s)|^2\,\mathrm{d}s>0$, the caplet paying $\delta_i(L_i(T_i)-K)^+$ at $T_{i+1}$ has price

$$
\delta_iP(0,T_{i+1})\big(L_i(0)\Phi(d_1)-K\Phi(d_2)\big),\qquad d_{1,2}=\frac{\ln(L_i(0)/K)\pm\tfrac12v_i^2}{v_i}.
$$

## Expansion

- Under $\mathbb{Q}^{i+1}$, $L_i$ is a martingale because $\delta_iL_iP(\cdot,T_{i+1})=P(\cdot,T_i)-P(\cdot,T_{i+1})$ is a traded portfolio.
- Construct all rates under $\mathbb{Q}^N$ by backward induction, using the density processes $(1+\delta_jL_j(t))/(1+\delta_jL_j(0))$ between adjacent forward measures to compute drifts.
- Positivity of the rates gives positive bond prices; the caplet price is a lognormal expectation under $\mathbb{Q}^{i+1}$.

## Depends on

- [Simple forward LIBOR rate](forward-libor-rate.md)

## Proof depends on

- [Change of numeraire and the forward measure](change-of-numeraire-forward-measure.md)

## Sources

- [A. Brace, D. Gatarek and M. Musiela, The market model of interest rate dynamics, Mathematical Finance 7 (1997), 127-155](https://doi.org/10.1111/1467-9965.00028)
