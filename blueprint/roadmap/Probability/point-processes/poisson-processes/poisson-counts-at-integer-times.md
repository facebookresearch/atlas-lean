# Strong law for unit-rate Poisson counts at integer times

Let $Y$ be a [unit-rate Poisson process](is-poisson-process.md) with $Y(0)=0$. Then

$$
\lim_{n\to\infty}\frac{Y(n)}{n}=1\qquad\text{almost surely},
$$

where $n$ runs through the positive integers.

## Depends on

- [Poisson process](is-poisson-process.md)

## Proof depends on

- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Expansion

Write $Y(n)=\sum_{j=0}^{n-1}(Y(j+1)-Y(j))$. The summands are independent, with the same $\operatorname{Poisson}(1)$ law and mean $1$. Apply the strong law for these increments. If the strong law is stated for the canonical coordinate process, transfer the measurable event of convergence along the sequence of increments using equality of their joint product laws.

## Sources

- A. L. Stolyar, [“Diffusion-scale tightness of invariant distributions of a large-scale flexible service system”](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/9DEAB8F690AEDE1987137517786E84C5/S0001867800007795a.pdf/diffusionscale_tightness_of_invariant_distributions_of_a_largescale_flexible_service_system.pdf), *Advances in Applied Probability* 47 (2015), 251–269, Proposition 4.2. Its stronger uniform increment law gives this case by taking the scale parameter $r=n$ and the increment interval $[0,n]$.
