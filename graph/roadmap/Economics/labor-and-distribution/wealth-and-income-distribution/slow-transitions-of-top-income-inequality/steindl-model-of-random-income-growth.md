
# Steindl model of random income growth

In the *Steindl model*, the logarithm $x \ge 0$ of each individual's income grows at a constant rate $\mu > 0$ and is reset to $0$ at Poisson rate $\delta > 0$. Its *stationary exponent* is $\zeta = \delta/\mu$, and the stationary density of log income is the exponential (Pareto in levels) density $p_\infty(x) = \zeta e^{-\zeta x}$ on $[0, \infty)$.

Given an initial density $p_0$ on $[0, \infty)$, a *transition* is a function $p \colon [0, \infty) \times [0, \infty) \to [0, \infty)$ with:

- (initial condition) $p(x, 0) = p_0(x)$ for $x > 0$;
- (reset flow) $p(0, t) = \delta/\mu$ for $t > 0$;
- (transport with decay) for every $(x, t)$ and every $s \ge 0$,

    $$p(x + \mu s,\ t + s) = e^{-\delta s}\, p(x, t).$$

The third condition is the forward equation $p_t = -\mu p_x - \delta p$ for $x > 0$, written along its characteristics so that it allows a discontinuity carried along a characteristic. The second condition says that the mass reset at rate $\delta$ enters at $x = 0$ with speed $\mu$.

## Depends on

None: the definition is stated directly in terms of real functions; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6):2071–2111, 2016, <https://doi.org/10.3982/ECTA13569> (version read: the typeset journal article): Section 4.2.3, the Steindl special case of the income process (1) with $\sigma = 0$ and resets to $0$, and its Kolmogorov forward equation (5) with $\sigma = 0$ for $x > 0$. This page states the forward equation in its integral form along characteristics, with the reset flux as a boundary condition; the source states the equation and the resulting stationary density.
