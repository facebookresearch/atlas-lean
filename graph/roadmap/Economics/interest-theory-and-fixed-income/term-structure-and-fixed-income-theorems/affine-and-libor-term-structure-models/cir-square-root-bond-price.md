# Cox-Ingersoll-Ross square-root bond price

When the risk-neutral short rate follows a square-root diffusion, zero-coupon bond prices are exponential-affine in the short rate with explicit coefficients built from a single constant combining mean reversion and volatility.

**Setting.** Under the pricing measure $\mathbb{Q}$,

$$
\mathrm{d}r_t=\kappa(\theta-r_t)\,\mathrm{d}t+\sigma\sqrt{r_t}\,\mathrm{d}W_t,\qquad r_0\ge0,
$$

with $\kappa,\theta,\sigma>0$. Put $\gamma=\sqrt{\kappa^2+2\sigma^2}>0$ and $\tau=T-t\ge0$.

**Theorem (Cox, Ingersoll and Ross 1985).** For $0\le t\le T$, $P(t,T)=A(\tau)e^{-B(\tau)r_t}$ with

$$
B(\tau)=\frac{2\big(e^{\gamma\tau}-1\big)}{(\gamma+\kappa)\big(e^{\gamma\tau}-1\big)+2\gamma},\qquad A(\tau)=\left(\frac{2\gamma\,e^{(\kappa+\gamma)\tau/2}}{(\gamma+\kappa)\big(e^{\gamma\tau}-1\big)+2\gamma}\right)^{2\kappa\theta/\sigma^2}.
$$

The common denominator is at least $2\gamma>0$. The functions solve the Riccati system $B'=1-\kappa B-\tfrac12\sigma^2B^2$, $(\ln A)'=-\kappa\theta B$, with $A(0)=1$, $B(0)=0$, and $B(\tau)\to2/(\gamma+\kappa)$ as $\tau\to\infty$.

**Proof idea.** Substitute the exponential-affine form into the pricing equation $\partial_tP+\kappa(\theta-r)\partial_rP+\tfrac12\sigma^2r\,\partial_{rr}P-rP=0$, $P(T,T)=1$, solve the Riccati system, and verify by Feynman-Kac.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)
- [Affine short-rate model](affine-short-rate-model.md)

## Proof depends on

None.

## Sources

- [J. C. Cox, J. E. Ingersoll Jr. and S. A. Ross, A theory of the term structure of interest rates, Econometrica 53 (1985), 385-407](https://doi.org/10.2307/1911242)
