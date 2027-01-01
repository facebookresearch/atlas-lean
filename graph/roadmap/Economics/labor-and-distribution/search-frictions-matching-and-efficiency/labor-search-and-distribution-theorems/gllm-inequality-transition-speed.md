# Gabaix-Lasry-Lions-Moll speed of Pareto tail transitions

For standard random growth with a reflecting barrier and death, the income distribution converges to its Pareto stationary law at an exponential rate equal to the death rate plus a drift term, $\delta+\mu^2/(2\sigma^2)$ for negative drift $\mu$, in the norm defined below. This is too slow to explain rapid rises in top inequality.

**Setting.** Log income follows the random growth process on $[0,\infty)$ with drift $\mu$, volatility $\sigma>0$, reflection at $0$, death rate $\delta\ge0$ and reinjection at $0$, with $\delta>0$ or $\mu<0$ so that a stationary density $p_\infty$ exists. For $\mu<0$ let $\pi_0(x)=\frac{2|\mu|}{\sigma^2}e^{2\mu x/\sigma^2}$ be the stationary density without resets, so $p_\infty=\pi_0$ if $\delta=0$. Convergence is measured in the $L^{2}$ norm weighted by $1/\pi_0$ and in total variation. Write $p_t$ for the density at time $t$.

**Theorem (Gabaix, Lasry, Lions and Moll 2016).** For the reflected process without resets ($\delta=0$, $\mu<0$), the weighted-$L^2$ convergence rate on the zero-mass subspace is $\mu^2/(2\sigma^2)$, the spectral gap of the conjugated reflected diffusion. With resets, $\delta>0$ and $\mu<0$, the two rates add: if the initial density satisfies $\int_0^\infty p_0^2/\pi_0\,dx<\infty$, then

$$
\Big(\int_0^\infty\frac{(p_t-p_\infty)^2}{\pi_0}\,dx\Big)^{1/2}\le e^{-\lambda t}\Big(\int_0^\infty\frac{(p_0-p_\infty)^2}{\pi_0}\,dx\Big)^{1/2},\qquad\lambda=\delta+\frac{\mu^2}{2\sigma^2},
$$

and no larger rate holds for all such densities. The $L^1$ distance is at most this weighted distance. For arbitrary initial laws and any $\mu$, if $\delta>0$, two copies coupled using the same reset times and diffusion after the first reset contract in total variation by at least the factor $e^{-\delta t}$. For $\mu\ge0$ only this last claim is made.

## Expansion

- Without resets write the forward equation as $\partial_tp=\mathcal{A}^{*}p$ and symmetrize the generator in the weighted space.
- For $\mu<0$ compute the spectrum of the reflected drifted Brownian generator in this space, whose gap is $\mu^{2}/(2\sigma^{2})$: zero is an eigenvalue, with eigenfunction $\pi_0$, and the continuous spectrum begins at that distance. For $\mu\ge0$ the process without resets has no stationary probability, so there is no such gap.
- Death with reinjection adds $\delta$ to the decay rate of differences: the mass reinjected at $0$ is the same for any two densities, so their difference solves $\partial_tq=\mathcal{A}^{*}q-\delta q$. Hence $q_t=e^{-\delta t}e^{t\mathcal{A}^{*}}q_0$. For $\mu<0$ the gap on the zero-mass subspace is therefore $\lambda$, and the density $p_\infty$ has finite norm, since its tail exponent $\zeta=(|\mu|+\sqrt{\mu^2+2\sigma^2\delta})/\sigma^2$ is at least $2|\mu|/\sigma^2$.
- For $\mu<0$ deduce the convergence bound and its sharpness from the spectral decomposition.

## Depends on

- [Random growth process for income or wealth](random-growth-income-process.md)

## Proof depends on

None.

## Sources

- [Gabaix, Lasry, Lions and Moll (2016), The Dynamics of Inequality, Econometrica 84, 2071-2111](https://doi.org/10.3982/ecta13569)
