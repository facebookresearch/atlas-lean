# Optimal stopping with time-varying decision boundaries under mixed task difficulty

When perceptual drift reliability varies randomly across trials under a positive sampling cost, the Bayes-optimal stopping rule obeys a free-boundary Bellman equation with time-varying boundaries that collapse when sufficiently hard trials are included in the difficulty mixture.

**Theorem.** Suppose on each trial the hidden stimulus sign $H \in \{-1, +1\}$ is drawn uniformly and the drift magnitude $\mu \ge 0$ is drawn from a non-degenerate prior distribution $\pi(\mu)$ on $[0, \infty)$, while the observer monitors $dX_t = H\mu\, dt + \sigma\, dW_t$ ($\sigma > 0$) at constant sampling cost $c > 0$ per unit time, receiving reward $R > 0$ for a correct choice and $0$ for an error. Let $g(t, X_t) = \mathbb{P}(H = +1 \mid t, X_t)$ be the posterior belief. Then the optimal stopping value function $V(g, t)$ solves the free-boundary Bellman equation

$$
\max\Bigl(\max(g, 1 - g) R - V(g, t),\; \partial_t V + \mathcal{A}_t V - c\Bigr) = 0,
$$

where $\mathcal{A}_t$ is the infinitesimal generator of the belief martingale $(g_t)$. For any non-degenerate prior $\pi$, the conditional expected drift $\mathbb{E}[\mu \mid t, X_t = x]$ is strictly decreasing in elapsed time $t$ at fixed $|x|$ (its time derivative equals $-(2\sigma^2)^{-1}\operatorname{Cov}(\mu, \mu^2 \mid t, x) < 0$), and the optimal continuation region $|X_t| < b(t)$ generally has a time-dependent boundary $b(t)$ (collapsing over time when sufficiently hard or zero-drift trials are present in $\pi$, whereas in the cost-free reward-rate model of Malhotra et al. 2018 mixtures of only easy and medium difficulties can yield constant or increasing optimal boundaries).

## Depends on

- [Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model](sprt-continuum-limit-to-drift-diffusion.md)
- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)

## Proof depends on

- [Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model](sprt-continuum-limit-to-drift-diffusion.md)
- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)

## Expansion

1. Derive the exact sufficient statistic $(t, X_t)$, posterior belief $g(t, x)$, and strict time-decrease of $\mathbb{E}[\mu \mid t, x]$ via the negative-covariance derivative identity in $t$.
2. Establish the Snell-envelope / dynamic-programming formulation of the reward-minus-cost optimal stopping problem and prove regularity of $V(g, t)$.
3. Characterize which difficulty priors $\pi(\mu)$ yield decreasing (collapsing) versus constant or increasing evidence-space boundaries $b(t)$ (Drugowitsch et al. 2012; Malhotra, Leslie, Ludwig, and Bogacz 2018), recovering constant SPRT thresholds in the point-mass limit.

## Sources

- J. Drugowitsch, R. Moreno-Bote, A. K. Churchland, M. N. Shadlen, and A. Pouget, "The cost of accumulating evidence in perceptual decision making," *Journal of Neuroscience* 32(11) (2012), 3612–3628. <https://doi.org/10.1523/JNEUROSCI.4010-11.2012>
- G. Malhotra, D. S. Leslie, C. J. H. Ludwig, and R. Bogacz, "Time-varying decision boundaries: insights from optimality analysis," *Psychonomic Bulletin & Review* 25(3) (2018), 971–996. <https://doi.org/10.3758/s13423-017-1340-6>
- G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Birkhäuser, 2006, Ch. VI, §21. <https://doi.org/10.1007/978-3-7643-7390-0>
