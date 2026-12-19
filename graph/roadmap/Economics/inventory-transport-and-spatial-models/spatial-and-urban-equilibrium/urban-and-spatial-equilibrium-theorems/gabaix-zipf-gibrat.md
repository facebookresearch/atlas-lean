# Gabaix Zipf's law from Gibrat's law

If normalised city sizes follow proportional random growth with a reflecting lower barrier, the stationary size distribution is Pareto, and when mean normalised size is fixed the tail exponent tends to one as the barrier shrinks: Zipf's law.

**Setting.** Normalised city size $S_t>0$ follows the reflected geometric Brownian motion

$$
dS_t=\mu S_t\,dt+\sigma S_t\,dW_t\quad\text{on}\ [s_{\min},\infty),
$$

with reflection at $s_{\min}>0$, drift $\mu<0$ and volatility $\sigma>0$, independent of size (Gibrat's law).

**Theorem (Gabaix 1999).**

1. The process has a unique stationary distribution, which is Pareto:

$$
\mathbb P(S>s)=\Big(\frac{s_{\min}}{s}\Big)^{\zeta},\qquad s\ge s_{\min},\qquad \zeta=1-\frac{2\mu}{\sigma^2}>1 .
$$

2. If the stationary mean equals a fixed normalised level $\bar S>s_{\min}$, then

$$
\zeta=\frac{\bar S}{\bar S-s_{\min}},
$$

so $\zeta\to 1$ as $s_{\min}/\bar S\to 0$.

## Expansion

- Write the stationary Kolmogorov forward equation for the density with a zero-flux condition at $s_{\min}$.
- Its solution on $[s_{\min},\infty)$ is $f(s)\propto s^{-\zeta-1}$ with $\zeta=1-2\mu/\sigma^2$; integrability and $\mu<0$ give $\zeta>1$.
- The Pareto mean is $\zeta s_{\min}/(\zeta-1)$; setting it equal to $\bar S$ and solving gives the formula for $\zeta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gabaix, X. (1999). Zipf's law for cities: an explanation. Quarterly Journal of Economics 114(3), 739–767. [doi:10.1162/003355399556133](https://doi.org/10.1162/003355399556133)
