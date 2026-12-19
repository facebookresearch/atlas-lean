# Quadrature log-likelihood of the Poisson log-concave model

On a grid $\lambda_1, \dots, \lambda_Q$ of real points, let $n_x$ be the number of bases with count $x$, for finitely many counts $x$, and assign an arbitrary real log-weight $\phi_q$ to each grid index $q$; the values of a latent log-density sampled on the grid are one application. The *quadrature log-likelihood* of the Poisson log-concave compound model is

$$\ell(\phi) = \sum_{x} n_x \log \sum_{q=1}^{Q} w_{xq}\, e^{\phi_q} \;-\; \Big(\sum_x n_x\Big) \log \sum_{q=1}^{Q} e^{\phi_q}, \qquad w_{xq} = \frac{e^{x\lambda_q - e^{\lambda_q}}}{x!},$$

the sums over $x$ running over the counts with $n_x > 0$ and $\log 0 = 0$.

## Related topics

- [`ℓ` is a log-likelihood](grid-log-likelihood-eq-sum-log.md)
- [The gradient of the quadrature log-likelihood](has-fderiv-at-grid-log-likelihood.md)
- [Is Maximum Likelihood Estimate](is-maximum-likelihood-estimate.md)
- [Concave Sequences](concave-sequences.md)
- [The discrete concavity constraint](antitone-grid-sub-of-concave-on.md)
- [Is Concave Projection](is-concave-projection.md)
- [Is Accelerated Proximal Ascent](is-accelerated-proximal-ascent.md)
- [Quadrature marginal of the Poisson log-concave model](quadrature-marginal-of-the-poisson-log-concave-model.md)

## Sources

- T. B. Hashimoto, M. D. Edwards and D. K. Gifford, "Universal count correction for high-throughput sequencing", PLoS Computational Biology 10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed" and Methods "Poisson log-concave distributions", <https://doi.org/10.1371/journal.pcbi.1003494>, PMCID PMC3945112.
