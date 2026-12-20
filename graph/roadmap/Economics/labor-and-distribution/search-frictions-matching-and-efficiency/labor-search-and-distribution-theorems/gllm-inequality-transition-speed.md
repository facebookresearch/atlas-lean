# Gabaix-Lasry-Lions-Moll speed of Pareto tail transitions

For standard random growth with a reflecting barrier and death, the income distribution converges to its Pareto stationary law at an exponential rate equal to the death rate plus a drift term, too slow to explain rapid rises in top inequality.

**Setting.** Log income follows the random growth process on $[0,\infty)$ with drift $\mu$, volatility $\sigma>0$, reflection at $0$, death rate $\delta\ge0$ and reinjection at $0$, with $\delta>0$ or $\mu<0$ so that a stationary density $p_\infty$ exists. Convergence is measured in the $L^{2}$ norm weighted by $1/p_\infty$.

**Theorem (Gabaix, Lasry, Lions and Moll 2016).** For the reflected process without resets ($\delta=0$, $\mu<0$), the weighted-$L^2$ convergence rate on the zero-mass subspace is $\mu^2/(2\sigma^2)$, the spectral gap of the conjugated reflected diffusion. Separately, if $\delta>0$, two copies coupled using the same reset times and diffusion after the first reset contract in total variation by at least the factor $e^{-\delta t}$. This does not assert that rate in the weighted-$L^2$ norm.

## Expansion

- Write the forward equation as $\partial_tp=\mathcal{A}^{*}p$ and symmetrize the generator in the weighted space.
- Compute the spectrum of the reflected drifted Brownian generator, whose gap is $\mu^{2}/(2\sigma^{2})$ when $\mu<0$ and zero otherwise.
- Death with reinjection adds $\delta$ to every nonzero eigenvalue, giving the spectral gap $\lambda$.
- Deduce the convergence bound and its sharpness from the spectral decomposition.

## Depends on

- [Random growth process for income or wealth](random-growth-income-process.md)

## Proof depends on

None.

## Sources

- [Gabaix, Lasry, Lions and Moll (2016), The Dynamics of Inequality, Econometrica 84, 2071-2111](https://doi.org/10.3982/ecta13569)
