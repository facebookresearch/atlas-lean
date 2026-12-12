# Random growth process for income or wealth

A random growth process models log income as Brownian motion with drift, stabilized by negative drift and a reflecting barrier or by death and reinjection; its stationary distribution has an exponential upper tail in logs, that is, a Pareto tail in levels.

**Setting.** Log income $x_t$ satisfies

$$
dx_t=\mu\,dt+\sigma\,dW_t,
$$

with $\mu\in\mathbb{R}$, $\sigma>0$ and $W$ a standard Brownian motion. Individuals die at Poisson rate $\delta\ge0$ and are replaced by newborns at $x=0$; when a reflecting barrier is imposed it sits at $x=0$ and the state space is $[0,\infty)$.

**Definition (Random growth process).** The cross-sectional density $p(x,t)$ solves the Kolmogorov forward equation

$$
\partial_t p=-\mu\,\partial_x p+\frac{\sigma^{2}}{2}\partial_{xx}p-\delta p\quad\text{on }x>0,
$$

For the reflected-and-reset model, the total inward boundary flux is $\mu p(0^+,t)-\tfrac{\sigma^2}{2}\partial_xp(0^+,t)=\delta$ for a normalized density; in the absence of resets it is zero. A stationary law exists when $\delta>0$ or, with reflection, when $\delta=0$ and $\mu<0$. Without reflection and with $\delta>0$, use the forward equation on $\mathbb R$ with source $\delta\,\delta_0$ at zero.

**Convention (Tail exponent).** For $x>0$ the stationary density is proportional to $e^{-\zeta x}$, where $\zeta>0$ is the positive root of $\frac{\sigma^{2}}{2}\zeta^{2}+\mu\zeta-\delta=0$ when $\delta>0$, namely

$$
\zeta=\frac{-\mu+\sqrt{\mu^{2}+2\sigma^{2}\delta}}{\sigma^{2}},
$$

and $\zeta=-2\mu/\sigma^{2}$ with reflection when $\delta=0$ and $\mu<0$. Income $e^{x}$ therefore has a Pareto upper tail with exponent $\zeta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Gabaix (2009), Power Laws in Economics and Finance, Annual Review of Economics 1, 255-294](https://doi.org/10.1146/annurev.economics.050708.142940)
