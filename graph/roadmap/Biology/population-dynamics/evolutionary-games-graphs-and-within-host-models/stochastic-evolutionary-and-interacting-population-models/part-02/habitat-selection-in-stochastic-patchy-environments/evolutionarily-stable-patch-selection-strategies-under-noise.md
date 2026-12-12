# Evolutionarily stable patch-selection strategies under environmental noise

In the stochastic patch model with growth rates $\mu \in \mathbb{R}^n$, intraspecific competition strengths $\kappa_i > 0$, noise covariance $\Sigma = (\sigma_{ij})$, and invasion rate

$$
\mathcal I(\alpha,\beta) = \beta\cdot\Big(\mu - \frac{\Sigma\beta}{2}\Big) - \frac{\langle\alpha,\beta\rangle_\kappa}{\langle\alpha,\alpha\rangle_\kappa}\;\alpha\cdot\Big(\mu - \frac{\Sigma\alpha}{2}\Big), \qquad \langle\alpha,\beta\rangle_\kappa = \sum_i \kappa_i\alpha_i\beta_i,
$$

a strategy $\alpha \in \Delta_n$ is an **evolutionarily stable strategy (ESS)** if it persists ($\alpha\cdot(\mu - \Sigma\alpha/2) > 0$) and $\mathcal I(\alpha,\beta) < 0$ for every $\beta \ne \alpha$.

**Theorem.** Assume $\Sigma$ is positive definite and $\max_\alpha \alpha\cdot(\mu - \Sigma\alpha/2) > 0$.

1. (Mixed ESS.) An ESS $\alpha$ with support $I \subseteq \{1,\dots,n\}$, $|I| \ge 2$, satisfies for all $i \in I$

$$
-\frac{\alpha\cdot\Sigma\alpha}{2} = \mu_i - \kappa_i\,\alpha_i\,\frac{\alpha\cdot(2\mu - \Sigma\alpha)}{2\langle\alpha,\alpha\rangle_\kappa} - \sum_{j=1}^n \sigma_{ij}\alpha_j .
$$

Conversely, if $I = \{1,\dots,n\}$, every strategy satisfying these equations is an ESS.

2. (Two patches.) For $n = 2$, a mixed ESS exists whenever, for both $i = 1,2$ and $j \ne i$,

$$
\mu_j - \frac{\sigma_{jj}}{2} > -\frac{\sigma_{jj}}{2} + \sigma_{ij} - \frac{\sigma_{ii}}{2}.
$$

Compared with the deterministic ideal free distribution ($\alpha_i \propto \mu_i/\kappa_i$ on the patches with $\mu_i > 0$), noise can make the ESS use sink patches with $\mu_i < 0$: spatial bet hedging.

## Remarks

**The source's claims beyond the statement above.**

For a single patch, Theorem 5.1 states: "The strategy $\alpha_i = 1$ and $\alpha_j = 0$ for $j \ne i$ is an ESS if and only if

$$
\mu_j - \frac{\sigma_{jj}}{2} < -\frac{\sigma_{jj}}{2} + \sigma_{ij} - \frac{\sigma_{ii}}{2} \qquad (5.2)
$$

for all $j \ne i$." As printed, the "only if" direction does not hold; the statement above does not include it. Its proof argues only that direction, with the strict inequality (Appendix D).

## Expansion

The source's proof of Theorem 5.1 (Appendix D, pp. 27–28) gives this: positive definiteness of $\Sigma$ makes $\beta \mapsto \mathcal I(\alpha,\beta)$ strictly concave, so, by the method of Lagrange multipliers, a persisting strategy that uses every patch is an ESS exactly when the partial derivatives $\partial \mathcal I/\partial \beta_i$ at $\beta = \alpha$ are equal across the patches, which gives the equations of item 1; a support of at least two patches is handled in the same way on the corresponding face of the simplex.

## Sources

- Steven N. Evans, Alexandru Hening, Sebastian J. Schreiber, "Protected polymorphisms and evolutionary stability of patch-selection strategies in stochastic environments", arXiv (2014); Journal of Mathematical Biology (2015). Section 5 (Theorem 5.1). <https://doi.org/10.48550/arXiv.1404.6759>. Published version: Journal of Mathematical Biology 71(2) (2015), 325–359, <https://doi.org/10.1007/s00285-014-0824-5>; locators above refer to the arXiv version.
