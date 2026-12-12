# Vasicek closed-form zero-coupon bond price

When the risk-neutral short rate is a mean-reverting Ornstein-Uhlenbeck process, zero-coupon bond prices are exponential-affine in the current short rate with explicit maturity coefficients.

**Setting.** Under the pricing measure $\mathbb{Q}$ the short rate satisfies

$$
\mathrm{d}r_t=\kappa(\theta-r_t)\,\mathrm{d}t+\sigma\,\mathrm{d}W_t,
$$

with $\kappa>0$, $\theta\in\mathbb{R}$, $\sigma>0$. Bond prices are $P(t,T)$ for $0\le t\le T$, and $\tau=T-t$.

**Theorem (Vasicek 1977).** For all $0\le t\le T$,

$$
P(t,T)=A(\tau)\,e^{-B(\tau)r_t},\qquad B(\tau)=\frac{1-e^{-\kappa\tau}}{\kappa},
$$

$$
\ln A(\tau)=\Big(\theta-\frac{\sigma^2}{2\kappa^2}\Big)\big(B(\tau)-\tau\big)-\frac{\sigma^2}{4\kappa}B(\tau)^2 .
$$

At $\tau=0$, $B=0$ and $A=1$. The yield $-\ln P(t,T)/\tau$ tends to $\theta-\sigma^2/(2\kappa^2)$ as $\tau\to\infty$.

**Proof idea.** The integral $\int_t^Tr_u\,\mathrm{d}u$ is conditionally Gaussian with mean $\theta\tau+(r_t-\theta)B(\tau)$ and variance $\frac{\sigma^2}{\kappa^2}\big(\tau-B(\tau)\big)-\frac{\sigma^2}{2\kappa}B(\tau)^2$; take the Gaussian Laplace transform.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)
- [Affine short-rate model](affine-short-rate-model.md)

## Proof depends on

None.

## Sources

- [O. Vasicek, An equilibrium characterization of the term structure, Journal of Financial Economics 5 (1977), 177-188](https://doi.org/10.1016/0304-405x(77)90016-2)
