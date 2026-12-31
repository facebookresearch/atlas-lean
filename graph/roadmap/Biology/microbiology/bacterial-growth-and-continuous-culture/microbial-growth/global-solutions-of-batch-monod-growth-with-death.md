# Global solutions of batch Monod growth with a first-order death rate

Let $\mu(S)=\mu_{\max}S/(K_S+S)$ be the [Monod specific growth rate](monod-growth-and-yield-model.md) with $\mu_{\max},K_S>0$, let $Y>0$ be the yield and $k_d>0$ a death rate, and let $X_0,S_0>0$. Consider the batch model with first-order death

$$
\frac{dX}{dt}=\bigl(\mu(S)-k_d\bigr)X,\qquad \frac{dS}{dt}=-\frac1Y\,\mu(S)\,X,\qquad X(0)=X_0,\quad S(0)=S_0 .
$$

There is exactly one solution on $[0,\infty)$ with $S>-K_S$. It satisfies $X(t)>0$ and $S(t)>0$ for all $t\ge0$, and both $S(t)$ and $X(t)+YS(t)$ are strictly decreasing. In particular $X(t)\le X_0+YS_0$ and $S(t)\le S_0$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md), for existence and uniqueness
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md), for the continuation of the solution while it stays in a compact part of the domain
- [Uniqueness for scalar linear equations through an integrating factor](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md), for the exponential formulas for $X$ and $S$
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for the exponents in these formulas

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. Monod, *The Growth of Bacterial Cultures*, Annual Review of Microbiology 3 (1949), 371–394, <https://doi.org/10.1146/annurev.mi.03.100149.002103> (not read; unverified), as background, for the growth law.
- The model with death in this form, the statement and its proof are derived here.
