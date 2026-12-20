# Efficient networks maximize mean-variance welfare

In the [technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md), for a network $\alpha$ let

$$W(\alpha, \mu, \Sigma) = E[y(\alpha)] - \tfrac12(\rho - 1)V[y(\alpha)],$$

with the moments of [moments of log GDP under a fixed network](moments-of-log-gdp-under-a-fixed-network.md).

**Theorem.**

1. For every network $\alpha$, the household's expected utility $E[u(Y(\alpha))]$ from the equilibrium consumption under $\alpha$ is a strictly increasing function of $W(\alpha, \mu, \Sigma)$. So the networks that maximize $E[u(Y(\alpha))]$ are exactly the maximizers of $W$ over $\mathcal A$, and a maximizer exists.
2. Fix $\mu$, and let $\alpha^0$ maximize $W(\cdot, \mu, 0)$. Then $E[y(\alpha^0)] \ge E[y(\alpha)]$ for every $\alpha \in \mathcal A$. In particular, for every covariance $\Sigma$, expected log GDP at a maximizer of $W(\cdot, \mu, \Sigma)$ is at most its value at $\Sigma = 0$.

**Proof.**

1. By [moments of log GDP under a fixed network](moments-of-log-gdp-under-a-fixed-network.md), $\log Y = y(\alpha) \sim N(E[y], V[y])$.
    - If $\rho = 1$, $u = \log$ and $E[u(Y)] = E[y] = W$.
    - If $\rho > 1$, $u(Y) = Y^{1-\rho}/(1-\rho)$, and the normal moment generating function gives

        $$E[u(Y)] = \frac{1}{1-\rho}\exp\bigl((1-\rho)E[y] + \frac12(1-\rho)^2V[y]\bigr) = \frac{1}{1-\rho}\exp\bigl((1-\rho)W\bigr).$$

        This is strictly increasing in $W$ because $1 - \rho < 0$.

    $W$ is continuous on the compact set $\mathcal A$: $a$ is smooth and $\omega(\alpha)$ is continuous there. So a maximizer exists.

2. $E[y(\alpha)] = \omega(\alpha)^{\top}(\mu + a(\alpha))$ does not depend on $\Sigma$, and $W(\cdot, \mu, 0) = E[y(\cdot)]$. Hence $\alpha^0$ maximizes $E[y]$ over $\mathcal A$, and in particular $E[y(\alpha^0)] \ge E[y(\alpha^*_\Sigma)]$ for any maximizer $\alpha^*_\Sigma$ of $W(\cdot, \mu, \Sigma)$. ∎

Since the first welfare theorem holds for each fixed network and each shock, the efficient networks of the source are the maximizers in part 1.

## Depends on

- [Moments of log GDP under a fixed network](moments-of-log-gdp-under-a-fixed-network.md)
- [Technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md)

## Proof depends on

- [Moments of log GDP under a fixed network](moments-of-log-gdp-under-a-fixed-network.md)

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Lemma 3 and Proposition 6, with proofs in Appendix A of the Supplementary Material, pages 4 and 12.
