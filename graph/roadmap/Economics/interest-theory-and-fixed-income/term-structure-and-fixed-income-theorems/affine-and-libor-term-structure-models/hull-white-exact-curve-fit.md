# Hull-White extended Vasicek fits the initial curve exactly

Letting the mean-reversion level of the Vasicek short rate depend on time allows the model to reproduce any smooth initial discount curve exactly, while keeping exponential-affine bond prices and closed-form bond options.

**Setting.** Under the pricing measure, $\mathrm{d}r_t=(\vartheta(t)-ar_t)\,\mathrm{d}t+\sigma\,\mathrm{d}W_t$ with $a,\sigma>0$ and $\vartheta$ continuous. Market discount factors satisfy $P^M(0,T)>0$ and $P^M(0,0)=1$ and have instantaneous forwards $f^M(0,T)=-\partial_T\ln P^M(0,T)$, assumed continuously differentiable in $T\ge0$. Put $B(t,T)=(1-e^{-a(T-t)})/a$.

**Theorem (Hull and White 1990).** The model satisfies $P(0,T)=P^M(0,T)$ for all $T\ge0$ if and only if $r_0=f^M(0,0)$ and

$$
\vartheta(t)=\partial_Tf^M(0,t)+af^M(0,t)+\frac{\sigma^2}{2a}\big(1-e^{-2at}\big),\qquad t\ge0 .
$$

Then $P(t,T)=A(t,T)e^{-B(t,T)r_t}$ with

$$
A(t,T)=\frac{P^M(0,T)}{P^M(0,t)}\exp\Big(B(t,T)f^M(0,t)-\frac{\sigma^2}{4a}\big(1-e^{-2at}\big)B(t,T)^2\Big),
$$

and zero-coupon bond options have the Vasicek-type closed form with $\sigma_p=\sigma\sqrt{(1-e^{-2a(T-t)})/(2a)}\,B(T,S)$ for an option expiring at $T$ on a bond maturing at $S>T$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)
- [Affine short-rate model](affine-short-rate-model.md)

## Proof depends on

- [Vasicek closed-form zero-coupon bond price](vasicek-gaussian-bond-price.md)

## Sources

- [J. Hull and A. White, Pricing interest-rate-derivative securities, Review of Financial Studies 3 (1990), 573-592](https://doi.org/10.1093/rfs/3.4.573)
