# Decay rate of the live biomass in batch Monod growth with death

Let $\mu(S)=\mu_{\max}S/(K_S+S)$ be the [Monod specific growth rate](monod-growth-and-yield-model.md) with $\mu_{\max},K_S>0$, let $Y>0$ be the yield and $k_d>0$ a death rate, and let $X_0,S_0>0$. Consider the batch model with first-order death

$$
\frac{dX}{dt}=\bigl(\mu(S)-k_d\bigr)X,\qquad \frac{dS}{dt}=-\frac1Y\,\mu(S)\,X,\qquad X(0)=X_0,\quad S(0)=S_0 .
$$

Let $(X,S)$ be its [global solution](global-solutions-of-batch-monod-growth-with-death.md), and let $r(t)=\mu(S(t))-k_d$. Then $r$ is strictly decreasing, the limit $S_\infty=\lim_{t\to\infty}S(t)$ exists with $0<S_\infty<S_0$, and

$$
r(t)\to r_\infty=\mu(S_\infty)-k_d<0,\qquad X(t)\to0,\qquad \frac1t\log X(t)\to r_\infty\qquad(t\to\infty).
$$

More precisely, $S_\infty\ge S_0\exp\Bigl(-\dfrac{\mu_{\max}(X_0+YS_0)}{k_d\,Y\,K_S}\Bigr)$, so some substrate is always left.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)
- [Global solutions of batch Monod growth with a first-order death rate](global-solutions-of-batch-monod-growth-with-death.md)

## Proof depends on

- [Global solutions of batch Monod growth with a first-order death rate](global-solutions-of-batch-monod-growth-with-death.md), for the signs, the strict monotonicity and the bound of $X+YS$
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for $\log X$, $\log S$ and $X+YS$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. Monod, *The Growth of Bacterial Cultures*, Annual Review of Microbiology 3 (1949), 371–394, <https://doi.org/10.1146/annurev.mi.03.100149.002103> (not read; unverified), as background, for the growth law.
- The model with death in this form, the statement and its proof are derived here.
