# Duffie-Kan characterization of exponential-affine bond prices

In a multifactor diffusion term-structure model, affine drift and squared diffusion give bond prices that are exponentials of affine functions of the state, with maturity coefficients solving Riccati equations, provided a discounted exponential is a true martingale. Conversely, exponential-affine prices for all maturities force affine drift and squared diffusion, provided the pricing equation holds at every state and the maturities give enough independent equations.

**Setting.** Let $X$ be an affine short-rate model on $\mathcal{D}\subseteq\mathbb{R}^n$ with drift $b_0+BX$, diffusion matrix $a(x)=a_0+\sum_ix_ia_i$ and short rate $r=c+d^\top X$, under the pricing measure $\mathbb{Q}$.

**Theorem (Duffie and Kan 1996).** Suppose $\alpha:[0,\bar\tau]\to\mathbb{R}$ and $\beta:[0,\bar\tau]\to\mathbb{R}^n$ solve

$$
\beta_i'(\tau)=-d_i+(B^\top\beta(\tau))_i+\tfrac12\beta(\tau)^\top a_i\beta(\tau),\qquad \alpha'(\tau)=-c+b_0^\top\beta(\tau)+\tfrac12\beta(\tau)^\top a_0\beta(\tau),
$$

with $\alpha(0)=0$, $\beta(0)=0$, and that $\exp\big(-\int_0^tr_u\,\mathrm{d}u+\alpha(T-t)+\beta(T-t)^\top X_t\big)$ is a true martingale on $[0,T]$. Then for $T-t\le\bar\tau$,

$$
P(t,T)=\exp\big(\alpha(T-t)+\beta(T-t)^\top X_t\big).
$$

Conversely, for a diffusion state with drift $\mu(x)$, diffusion matrix $\sigma\sigma^\top(x)$ and affine short rate, if bond prices are exponential-affine in the state for all maturities, the pricing equation $-\partial_\tau P+\mu^\top\nabla P+\tfrac12\operatorname{tr}(\sigma\sigma^\top\nabla^2P)-rP=0$ holds at every state $x$, not only at almost every one, and the linear functionals $(b,a)\mapsto\beta(\tau)^\top b+\tfrac12\beta(\tau)^\top a\beta(\tau)$ over maturities span the dual of $\mathbb R^n\times\operatorname{Sym}_n$, then $\mu$ and $\sigma\sigma^\top$ are affine.

## Expansion

- Insert $P=\exp(\alpha+\beta^\top x)$ in the pricing equation $-\partial_\tau P+\mu^\top\nabla P+\tfrac12\operatorname{tr}(\sigma\sigma^\top\nabla^2P)-rP=0$.
- Match constant and linear terms in $x$ to obtain the Riccati system.
- Verify the representation by the martingale hypothesis; for the converse, invert the linear system in $n+n(n+1)/2$ maturities giving independent equations to express $\mu$ and $\sigma\sigma^\top$ as affine functions.

## Depends on

- [Affine short-rate model](affine-short-rate-model.md)
- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [D. Duffie and R. Kan, A yield-factor model of interest rates, Mathematical Finance 6 (1996), 379-406](https://doi.org/10.1111/j.1467-9965.1996.tb00123.x)
