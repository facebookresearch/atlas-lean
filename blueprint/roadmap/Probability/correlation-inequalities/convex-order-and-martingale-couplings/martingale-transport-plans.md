# Martingale transport plans

For $\mu, \nu \in \mathcal P_1(\mathbb R)$, a *martingale transport plan* (martingale coupling) from $\mu$ to $\nu$ is a [coupling](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/couplings.md) $\pi$ of $\mu$ and $\nu$ that has a [regular conditional distribution](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md) $(\pi_x)_{x \in \mathbb R}$ of the second coordinate given the first with $\int |y|\,d\pi_x(y) < \infty$ and $\int y\,d\pi_x(y) = x$ for $\mu$-almost every $x$. Their set is $\Pi_M(\mu, \nu)$.

## Expansion

Statement prerequisites:

- [Couplings](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/couplings.md)
- [Regular conditional distribution (kernel form)](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.1 (the definition of $\Pi_M(\mu, \nu)$ through the disintegration $(\pi_x)$ with respect to the first marginal).
