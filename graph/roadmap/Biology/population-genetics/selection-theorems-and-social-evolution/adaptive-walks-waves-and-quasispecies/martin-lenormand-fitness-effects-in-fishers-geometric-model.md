# Martin–Lenormand distribution of mutation fitness effects in Fisher's geometric model

With Gaussian mutation effects on many phenotypic traits and quadratic log-fitness around an optimum, the selection coefficients of random mutations follow a displaced gamma-type distribution; Martin and Lenormand derived its parameters and the resulting relation between mean and variance of mutation effects.

Let a genotype at the optimum have phenotype $0 \in \mathbb{R}^n$, let log fitness be $\log w(z) = -\tfrac12 z^{\mathsf T}Sz$ with $S$ positive definite, and let mutations add $\Delta z \sim N(0, M)$ with $M$ positive definite; let $s = \log w(\Delta z)$ be the selection coefficient of a random mutation.

**Theorem (Martin and Lenormand, 2006).** Under the hypotheses above, $-2s = \Delta z^{\mathsf T}S\Delta z$ is a weighted sum of independent $\chi^2_1$ variables with weights the eigenvalues $\lambda_i$ of $M^{1/2}SM^{1/2}$, so $s \le 0$ and

$$
\mathbb{E}[s] = -\tfrac12\sum_i \lambda_i, \qquad \operatorname{Var}(s) = \tfrac12\sum_i \lambda_i^2, \qquad \frac{\operatorname{Var}(s)}{\mathbb{E}[s]^2} = \frac{2}{n_e},
$$

where $n_e = (\sum\lambda_i)^2/\sum\lambda_i^2 \le n$ is the effective dimension, and $-s$ is approximately gamma distributed with shape $n_e/2$; away from the optimum the law is a displaced (non-central) version with a positive tail of beneficial mutations.

## Depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)

## Proof depends on

- [Probability that a random mutation is beneficial](../../fisher-s-geometric-model-of-adaptation/beneficial-prob.md)
- [A standard Gaussian quadratic form has a weighted chi-square law](../../../statistical-genetics/association-tests/skat-variance-component-test/std-gaussian-map-inner-eq-weighted-chi-s.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivariate Gaussian mutation and quadratic fitness.
2. Quadratic form of Gaussian vectors and its law.
3. Displaced gamma approximation and moment relations.

## Sources

- [G. Martin and T. Lenormand, *A general multivariate extension of Fisher's geometrical model and the distribution of mutation fitness effects across species*, Evolution 60 (2006), 893–907](https://doi.org/10.1111/j.0014-3820.2006.tb01169.x)
