# Maximal and reflection-maximal couplings of Metropolis–Hastings kernels

A faithful coupling of a Metropolis–Hastings kernel couples proposals maximally (or by reflection-maximal coupling) and reuses a single uniform variate $U \sim \mathrm{Unif}[0, 1]$ for both acceptance tests, preserving exact marginal transitions and diagonal stickiness.

Let $P$ be a Metropolis–Hastings kernel on $(\mathcal{X}, \mathcal{B})$ with target density $\pi$, proposal kernel $Q(x, dy) = q(x, y)\lambda(dy)$, and acceptance probability $\alpha(x, x^*) = \min\bigl(1, \frac{\pi(x^*) q(x^*, x)}{\pi(x) q(x, x^*)}\bigr)$ (taken to be $1$ when $\pi(x)q(x, x^*) = 0$). From current pair $(x, y) \in \mathcal{X}^2$, one step of the **coupled Metropolis–Hastings kernel** $\bar{P}$ proceeds as follows:

1. Draw a coupled proposal pair $(x^*, y^*)$ from a maximal coupling (or, for isotropic Gaussian proposals on $\mathbb{R}^d$, the reflection-maximal coupling) of $Q(x, \cdot)$ and $Q(y, \cdot)$, with $x^* = y^*$ whenever $x = y$.
2. Draw a single common uniform random variable $U \sim \mathrm{Unif}[0, 1]$ independent of $(x^*, y^*)$.
3. Set $X' = x^*$ if $U \le \alpha(x, x^*)$ and $X' = x$ otherwise; set $Y' = y^*$ if $U \le \alpha(y, y^*)$ and $Y' = y$ otherwise.

Because $(x^*, y^*)$ has marginals $Q(x, \cdot)$ and $Q(y, \cdot)$ and $U$ is uniform on $[0, 1]$, $\bar{P}$ is a faithful Markovian coupling of $P$. Whenever $x^* = y^*$ and $U \le \min(\alpha(x, x^*), \alpha(y, x^*))$, both chains accept the identical proposal and coalesce.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/general-state-metropolis-hastings-reversibility.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §4.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- G. Wang, J. O'Leary, and P. E. Jacob, *Maximal couplings of the Metropolis–Hastings algorithm*, in Proceedings of AISTATS 2021, PMLR 130 (2021), 1225–1233, [PMLR](https://proceedings.mlr.press/v130/wang21d.html).
