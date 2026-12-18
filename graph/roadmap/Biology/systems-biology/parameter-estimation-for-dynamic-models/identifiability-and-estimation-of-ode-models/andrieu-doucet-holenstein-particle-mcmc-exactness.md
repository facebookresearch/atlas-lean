# Andrieu-Doucet-Holenstein theorem: particle MCMC samplers target the exact posterior for any number of particles

Particle Markov chain Monte Carlo samplers, which plug a particle-filter likelihood estimate into Metropolis-Hastings or run conditional particle filters inside Gibbs sampling, target the exact posterior for any number of particles.

Let a state-space model have parameter $\theta$ with prior $p(\theta)$, latent Markov states $x_{1:T}$ and observations $y_{1:T}$, with posterior $p(\theta,x_{1:T}\mid y_{1:T})$. A sequential Monte Carlo filter with $N\ge1$ particles, multinomial resampling and importance densities positive wherever the target is positive produces an estimate $\hat p_\theta(y_{1:T})$ of the likelihood and a random particle path.

**Theorem (Andrieu, Doucet and Holenstein, 2010).** Under the hypotheses above, the particle marginal Metropolis-Hastings chain, which proposes $\theta'$ from $q(\cdot\mid\theta)$, runs the filter at $\theta'$ and accepts with probability $\min\{1,\hat p_{\theta'}(y)p(\theta')q(\theta\mid\theta')/(\hat p_\theta(y)p(\theta)q(\theta'\mid\theta))\}$, and the particle Gibbs chain with conditional sequential Monte Carlo, both leave invariant a distribution on an extended space whose marginal in $(\theta,x_{1:T})$ is:

$$
\pi(\theta,x_{1:T})=p(\theta,x_{1:T}\mid y_{1:T})\qquad\text{for every }N\ge1 .
$$

The key fact is that $\hat p_\theta(y_{1:T})$ is an unbiased estimator of $p_\theta(y_{1:T})$; ergodicity of the chains holds under standard irreducibility and aperiodicity conditions stated in the source.

## Depends on

None.

## Proof depends on

- [The target is stationary for Metropolis–Hastings](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/markov-chain-monte-carlo/invariant-mh-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. State-space models and sequential Monte Carlo; unbiasedness of the likelihood estimate.
2. Extended target on parameters, particles and ancestral indices.
3. Particle marginal Metropolis-Hastings and particle Gibbs as standard MCMC on the extended space, using invariance of Metropolis-Hastings kernels.
4. Exactness of the marginal and convergence results.

## Sources

- [C. Andrieu, A. Doucet and R. Holenstein, *Particle Markov chain Monte Carlo methods*, Journal of the Royal Statistical Society Series B 72(3) (2010), 269-342.](https://doi.org/10.1111/j.1467-9868.2009.00736.x)
