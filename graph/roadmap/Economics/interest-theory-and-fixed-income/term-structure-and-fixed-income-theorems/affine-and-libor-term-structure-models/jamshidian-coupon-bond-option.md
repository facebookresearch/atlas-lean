# Jamshidian decomposition of coupon-bond options

In a one-factor short-rate model where bond prices fall as the rate rises, an option on a coupon bond equals a portfolio of options on its zero-coupon components, with strikes read off at the critical short rate.

**Setting.** Let the short rate $r$ take values in an interval $\mathcal{I}$, and suppose $P(T_0,T_i)=p_i(r_{T_0})$ for continuous strictly decreasing functions $p_i$ on $\mathcal{I}$. A coupon bond pays $c_i>0$ at $T_i>T_0$, $i=1,\dots,n$. Fix a strike $K$ with $\inf_{\mathcal{I}}\sum_ic_ip_i<K<\sup_{\mathcal{I}}\sum_ic_ip_i$.

**Theorem (Jamshidian 1989).** There is a unique $r^\ast\in\mathcal{I}$ with $\sum_ic_ip_i(r^\ast)=K$. With $K_i=p_i(r^\ast)$, pathwise

$$
\Big(\sum_{i=1}^nc_iP(T_0,T_i)-K\Big)^+=\sum_{i=1}^nc_i\big(P(T_0,T_i)-K_i\big)^+,
$$

so the call on the coupon bond expiring at $T_0$ is worth $\sum_ic_i\,\mathrm{ZBC}(0,T_0,T_i,K_i)$, the same for puts. In the Vasicek model with $\kappa,\sigma>0$ and positive option expiry $T_0$,

$$
\mathrm{ZBC}(0,T_0,T,K)=P(0,T)\Phi(h)-KP(0,T_0)\Phi(h-\sigma_p),\quad \sigma_p=\sigma\sqrt{\tfrac{1-e^{-2\kappa T_0}}{2\kappa}}\,\frac{1-e^{-\kappa(T-T_0)}}{\kappa},
$$

with $h=\sigma_p^{-1}\ln\big(P(0,T)/(KP(0,T_0))\big)+\sigma_p/2$. At $T_0=0$, where $\sigma_p=0$, the option is worth its intrinsic value.

**Proof idea.** If $r_{T_0}<r^\ast$ every $P(T_0,T_i)$ exceeds $K_i$ and both sides equal $\sum_ic_iP(T_0,T_i)-K$; otherwise both vanish.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

- [Vasicek closed-form zero-coupon bond price](vasicek-gaussian-bond-price.md)

## Sources

- [F. Jamshidian, An exact bond option formula, Journal of Finance 44 (1989), 205-209](https://doi.org/10.1111/j.1540-6261.1989.tb02413.x)
