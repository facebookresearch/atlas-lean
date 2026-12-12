# Jamshidian swap market model and Black swaption formula

The forward swap rate is a martingale under the measure that uses the swap annuity as numeraire; if it is lognormal there, payer swaptions are priced exactly by the Black formula scaled by the annuity.

**Setting.** Let $T_n<\dots<T_N$, $\delta_i=T_{i+1}-T_i>0$, and positive bond prices. The annuity is $A(t)=\sum_{i=n}^{N-1}\delta_iP(t,T_{i+1})>0$ and the forward swap rate is

$$
S(t)=\frac{P(t,T_n)-P(t,T_N)}{A(t)},\qquad 0\le t\le T_n .
$$

Assume that $\mathcal{F}_0$ is trivial, and let $\mathbb{Q}^A$ be the measure with numeraire $A$, under which the bond prices divided by $A$ are true martingales.

**Theorem (Jamshidian 1997).** The process $S$ is a $\mathbb{Q}^A$-martingale on $[0,T_n]$, and the payer swaption with strike $K$ has payoff $A(T_n)(S(T_n)-K)^+$ at $T_n$ and price $A(0)\,\mathbb{E}_{\mathbb{Q}^A}[(S(T_n)-K)^+]$. If moreover $S(0)>0$ and $\mathrm{d}S=S\,\sigma(t)\,\mathrm{d}W^A$ with deterministic $\sigma$, $v^2=\int_0^{T_n}\sigma(t)^2\,\mathrm{d}t>0$ finite, and $K>0$, then

$$
\text{price}=A(0)\big(S(0)\Phi(d_1)-K\Phi(d_2)\big),\qquad d_{1,2}=\frac{\ln(S(0)/K)\pm\tfrac12v^2}{v}.
$$

The swap rate is the average of the forward rates $L_i(t)$ with weights $\delta_iP(t,T_{i+1})/A(t)$, so lognormal swap and lognormal LIBOR models are in general mutually inconsistent.

**Proof idea.** $S(t)A(t)=P(t,T_n)-P(t,T_N)$ is a traded portfolio, so $S=SA/A$ is a martingale in the annuity numeraire; at $T_n$ the swap is worth $A(T_n)(S(T_n)-K)$.

## Depends on

- [Simple forward LIBOR rate](forward-libor-rate.md)
- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

- [Change of numeraire and the forward measure](change-of-numeraire-forward-measure.md)

## Sources

- [F. Jamshidian, LIBOR and swap market models and measures, Finance and Stochastics 1 (1997)](https://doi.org/10.1007/s007800050026)
