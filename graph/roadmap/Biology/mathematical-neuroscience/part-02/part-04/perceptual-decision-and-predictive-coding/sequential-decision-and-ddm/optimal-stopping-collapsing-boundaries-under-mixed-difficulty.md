# Optimal stopping with time-varying decision boundaries under mixed task difficulty

When perceptual drift reliability varies randomly across trials under a positive sampling cost, the Bayes-optimal stopping rule obeys a Bellman recursion with time-varying boundaries that collapse when sufficiently hard trials are included in the difficulty mixture.

**Theorem.** Suppose on each trial the hidden stimulus sign $H \in \{-1, +1\}$ is drawn uniformly and the drift magnitude $\mu \ge 0$ is drawn from a non-degenerate prior distribution $\pi(\mu)$ on $[0, \infty)$, while the observer monitors $dX_t = H\mu\, dt + \sigma\, dW_t$ ($\sigma > 0$) at constant sampling cost $c > 0$ per unit time, receiving reward $R > 0$ for a correct choice and $0$ for an error. Let $g(t, X_t) = \mathbb{P}(H = +1 \mid t, X_t)$ be the posterior belief. Then, for a time step $\delta t > 0$, the value function $V(g, t)$ satisfies the Bellman recursion

$$
V(g, t) = \max\Bigl(\max(g, 1 - g)\, R,\; \bigl\langle V\bigl(g(t + \delta t), t + \delta t\bigr)\bigr\rangle - c\, \delta t\Bigr),
$$

where $\langle \cdot \rangle$ is the expectation over the belief at time $t + \delta t$ given belief $g$ at time $t$ (Drugowitsch et al. 2012, Methods). The optimal continuation region $|X_t| < b(t)$ generally has a time-dependent boundary $b(t)$ (collapsing over time when sufficiently hard or zero-drift trials are present in $\pi$, whereas in the cost-free reward-rate model of Malhotra et al. 2018 mixtures of only easy and medium difficulties can yield constant or increasing optimal boundaries).

## Depends on

- [Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model](sprt-continuum-limit-to-drift-diffusion.md)
- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)

## Proof depends on

- [Continuum limit of the Gaussian SPRT to the two-boundary drift–diffusion model](sprt-continuum-limit-to-drift-diffusion.md)
- [Wald–Wolfowitz theorem: optimality of the SPRT](../../../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/sprt-wald-wolfowitz.md)
- [Endpoint sufficiency for a Gaussian drift prior](gaussian-drift-endpoint-sufficiency.md)
- [Evidence thresholds for symmetric Gaussian-prior belief bounds](gaussian-prior-belief-to-evidence-thresholds.md)

## Expansion


1. Derive the exact sufficient statistic $(t, X_t)$ and posterior belief $g(t, x)$.
2. Establish the Snell-envelope / dynamic-programming formulation of the reward-minus-cost optimal stopping problem, and prove regularity of $V(g, t)$.
3. Characterize which difficulty priors $\pi(\mu)$ yield decreasing (collapsing) versus constant or increasing evidence-space boundaries $b(t)$ (Drugowitsch et al. 2012; Malhotra, Leslie, Ludwig, and Bogacz 2018), recovering constant SPRT thresholds in the point-mass limit.

The Gaussian endpoint and threshold lemmas cover item 1 only for observations on a finite time grid with unit noise and a centered Gaussian signed-drift prior, and translate symmetric belief bounds into evidence bounds in that case. For noise scale $\sigma$ the time $t$ adds $t/\sigma^2$ to the posterior precision, and sufficiency for the continuously monitored path remains to be proved. The general-prior calculation and the optimal-stopping and boundary-shape results in items 2 and 3 are outside the scope of these lemmas.

## Sources

- J. Drugowitsch, R. Moreno-Bote, A. K. Churchland, M. N. Shadlen, and A. Pouget, "The cost of accumulating evidence in perceptual decision making," *Journal of Neuroscience* 32(11) (2012), 3612–3628, Methods (Bellman recursion) and Results (the belief bound collapses to 1/2 when evidence strength varies). <https://doi.org/10.1523/JNEUROSCI.4010-11.2012>
- G. Malhotra, D. S. Leslie, C. J. H. Ludwig, and R. Bogacz, "Time-varying decision boundaries: insights from optimality analysis," *Psychonomic Bulletin & Review* 25(3) (2018), 971–996, section on mixed difficulty. <https://doi.org/10.3758/s13423-017-1340-6>
- G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Birkhäuser, 2006, Ch. VI, §21. <https://doi.org/10.1007/978-3-7643-7390-0>
