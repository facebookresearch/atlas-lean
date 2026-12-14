# Evolutionarily stable patch-selection strategies under environmental noise

In the [stochastic patch model](../../part-03/noisy-patch-model.md) with growth rates $\mu \in \mathbb{R}^n$, intraspecific competition strengths $\kappa_i > 0$, noise covariance $\Sigma = (\sigma_{ij})$, and [invasion rate](../../part-03/invasion-rate.md)

$$
\mathcal I(\alpha,\beta) = \beta\cdot\Big(\mu - \frac{\Sigma\beta}{2}\Big) - \frac{\langle\alpha,\beta\rangle_\kappa}{\langle\alpha,\alpha\rangle_\kappa}\;\alpha\cdot\Big(\mu - \frac{\Sigma\alpha}{2}\Big), \qquad \langle\alpha,\beta\rangle_\kappa = \sum_i \kappa_i\alpha_i\beta_i,
$$

a strategy $\alpha \in \Delta_n$ is an [**evolutionarily stable strategy (ESS)**](../../part-03/is-ess.md) if it persists ($\alpha\cdot(\mu - \Sigma\alpha/2) > 0$) and $\mathcal I(\alpha,\beta) < 0$ for every $\beta \ne \alpha$.

**Theorem.** Assume $\Sigma$ is positive definite and $\max_\alpha \alpha\cdot(\mu - \Sigma\alpha/2) > 0$, the maximum over $\alpha \in \Delta_n$.

1. (ESS equations.) An ESS $\alpha$ satisfies, at every patch $i$ with $\alpha_i > 0$,

$$
-\frac{\alpha\cdot\Sigma\alpha}{2} = \mu_i - \kappa_i\,\alpha_i\,\frac{\alpha\cdot(2\mu - \Sigma\alpha)}{2\langle\alpha,\alpha\rangle_\kappa} - \sum_{j=1}^n \sigma_{ij}\alpha_j .
$$

Conversely, every strategy $\alpha \in \Delta_n$ that satisfies these equations at every patch $i \in \{1,\dots,n\}$ is an ESS.

2. (One patch.) The strategy $\alpha_i = 1$, $\alpha_j = 0$ for $j \ne i$, is an ESS if and only if, for all $j \ne i$,

$$
\mu_j - \frac{\sigma_{jj}}{2} \le -\frac{\sigma_{jj}}{2} + \sigma_{ij} - \frac{\sigma_{ii}}{2}.
$$

3. (Two patches.) For $n = 2$, an ESS that uses both patches exists whenever, for both $i = 1,2$ and $j \ne i$,

$$
\mu_j - \frac{\sigma_{jj}}{2} > -\frac{\sigma_{jj}}{2} + \sigma_{ij} - \frac{\sigma_{ii}}{2}.
$$

## Remarks

**The source's claims beyond the statement above.**

For a single patch, Theorem 5.1 states: "The strategy $\alpha_i = 1$ and $\alpha_j = 0$ for $j \ne i$ is an ESS if and only if

$$
\mu_j - \frac{\sigma_{jj}}{2} < -\frac{\sigma_{jj}}{2} + \sigma_{ij} - \frac{\sigma_{ii}}{2} \qquad (5.2)
$$

for all $j \ne i$." As printed, with the strict inequality, the "only if" direction does not hold; item 2 above has the non-strict inequality, for which both directions hold. The source's proof argues only the "only if" direction, with the strict inequality (Appendix D).

## Sources

- Steven N. Evans, Alexandru Hening, Sebastian J. Schreiber, "Protected polymorphisms and evolutionary stability of patch-selection strategies in stochastic environments", arXiv (2014); Journal of Mathematical Biology (2015). Section 5 (Theorem 5.1). <https://doi.org/10.48550/arXiv.1404.6759>. Published version: Journal of Mathematical Biology 71(2) (2015), 325–359, <https://doi.org/10.1007/s00285-014-0824-5>; locators above refer to the arXiv version.
