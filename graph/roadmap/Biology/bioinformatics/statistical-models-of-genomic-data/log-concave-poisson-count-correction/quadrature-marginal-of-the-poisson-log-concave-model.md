# Quadrature marginal of the Poisson log-concave model

Replace the integrals of the [Poisson log-concave compound model](poisson-log-concave-compound-model-for-read-counts.md) by sums over a grid $\lambda_1, \dots, \lambda_Q$ of real points, and assign an arbitrary real log-weight $\phi_q$ to each grid index $q$; the values of a latent log-density sampled on the grid are one application. The *quadrature marginal probability* of a count $x \in \mathbb N$ is

$$P^Q_\phi(x) = \frac{\sum_{q=1}^{Q} w_{xq}\, e^{\phi_q}}{\sum_{q=1}^{Q} e^{\phi_q}}, \qquad w_{xq} = \frac{e^{x\lambda_q - e^{\lambda_q}}}{x!}.$$

The grid points need not be distinct or ordered, and repeated points may carry different log-weights. On a nonempty grid $P^Q_\phi$ is a probability mass function; on the empty grid it is $0$.

## Related topics

- [The quadrature masses sum to one](has-sum-grid-marginal.md)
- [Quadrature mixed Poisson mass identity](grid-marginal-eq-poisson-mixture-real.md)

## Sources

- T. B. Hashimoto, M. D. Edwards and D. K. Gifford, "Universal count correction for high-throughput sequencing", PLoS Computational Biology 10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed" and Methods "Poisson log-concave distributions", <https://doi.org/10.1371/journal.pcbi.1003494>, PMCID PMC3945112.
