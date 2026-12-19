# Atar-Zeitouni: observation-uniform Lyapunov exponent bound for finite-state nonlinear filters

For a finite-state Markov chain observed in white noise, the top Lyapunov exponent of the distance between filters started from different priors is at most minus twice the smallest geometric mean of opposite transition rates, uniformly in the observation function and noise level.

**Theorem (Atar–Zeitouni).** Let $X$ be a continuous-time Markov chain on $\{1,\dots,d\}$, $d\ge2$, with rate matrix $\Lambda=(\lambda_{pq})$, ergodic with invariant law $\mu$, and let $Y_t=\int_0^th(X_s)ds+\sigma W_t$ with $h\in\mathbb R^d$, $\sigma>0$ and $W$ a standard Brownian motion independent of $X$. For initial laws $\beta',\beta''$ with positive entries, let $\pi^{\beta'}_t,\pi^{\beta''}_t$ be the Wonham filters started from them and driven by the same observations, and let

$$
\gamma_\sigma(\beta',\beta'')=\limsup_{t\to\infty}\frac1t\log\big\|\pi^{\beta'}_t-\pi^{\beta''}_t\big\| .
$$

Then, almost surely,

$$
\gamma_\sigma(\beta',\beta'')\le-2\min_{p\ne q}\sqrt{\lambda_{pq}\lambda_{qp}},
$$

uniformly in $\sigma>0$ and $h$. In particular, if all off-diagonal rates are positive, the filter forgets its initial condition exponentially fast whatever the observations.

## Expansion

The unnormalized Wonham filter evolves by a linear stochastic flow of positive matrices; its action on the simplex contracts the Hilbert projective metric, and the contraction rate over short time intervals is controlled by the signal generator alone, since the observation term only rescales coordinates and does not change projective distances. Comparing projective and norm distances yields the uniform bound. A good expansion adds pages for the Hilbert projective metric on the simplex, the projective contraction of the Wonham flow and the comparison with norms.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Zakai equation for the unnormalized conditional distribution](zakai-equation-for-the-unnormalized-filter.md)
- [Wonham filter for a finite-state Markov chain observed in white noise](wonham-filter-for-a-markov-chain-in-white-noise.md)

## Sources

- R. Atar, O. Zeitouni, *Lyapunov exponents for finite state nonlinear filtering*, SIAM Journal on Control and Optimization 35(1):36-55, 1997. Main theorem (uniform bound on the top Lyapunov exponent).
- P. Baxendale, P. Chigansky, R. Liptser, *Asymptotic stability of the Wonham filter: ergodic and nonergodic signals*, SIAM Journal on Control and Optimization 43(2):643-669, 2004 (numbering as in arXiv:math/0205230v3). Section 1, equation (1.10), which states the Atar-Zeitouni bound. [https://arxiv.org/abs/math/0205230](https://arxiv.org/abs/math/0205230)
