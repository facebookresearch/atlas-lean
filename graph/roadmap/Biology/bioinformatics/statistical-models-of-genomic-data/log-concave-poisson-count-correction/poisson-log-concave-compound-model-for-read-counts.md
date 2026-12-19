# Poisson log-concave compound model for read counts

Let $\phi : \mathbb R \to \mathbb R$ be the logarithm of an unnormalized density of a latent log-rate $\lambda$ (log-concave when $\phi$ is concave). In the *Poisson log-concave compound model*, when $e^{\phi}$ is integrable, a count $x \in \mathbb N$ arises from $\lambda$ with density proportional to $e^{\phi(\lambda)}$ and, given $\lambda$, a Poisson law with rate $e^{\lambda}$. The marginal probability of a count $x$ is defined for every $\phi$ as

$$P_\phi(x) = \frac{\displaystyle\int_{\mathbb R}\frac{e^{x\lambda - e^{\lambda}}}{x!}\,e^{\phi(\lambda)}\,d\lambda}{\displaystyle\int_{\mathbb R}e^{\phi(\lambda)}\,d\lambda},$$

with Lebesgue integrals over $\mathbb R$. No concavity of $\phi$ is assumed by the formula. When $e^{\phi}$ is integrable, $P_\phi$ is a probability mass function; otherwise the normalizing integral is taken to be $0$, and then $P_\phi(x) = 0$ for every $x$.

## Related topics

- [Normalization](has-sum-marginal.md)
- [Mixed Poisson mass identity](marginal-eq-poisson-mixture-real.md)
- [Poisson log-concave read-count model and quadrature estimation](poisson-log-concave-model.md)
- [Quadrature marginal of the Poisson log-concave model](quadrature-marginal-of-the-poisson-log-concave-model.md)
- [Quadrature log-likelihood of the Poisson log-concave model](quadrature-log-likelihood-of-the-poisson-log-concave-model.md)

## Sources

- T. B. Hashimoto, M. D. Edwards and D. K. Gifford, "Universal count correction for high-throughput sequencing", PLoS Computational Biology 10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed" and Methods "Poisson log-concave distributions", <https://doi.org/10.1371/journal.pcbi.1003494>, PMCID PMC3945112.
