# Customers and employment under Pareto techniques

Consider the economy of [random techniques and supply chains](random-techniques-and-supply-chains.md) under the source's Assumption 2: for each producer, the number of upstream techniques with productivity above $z$ is Poisson with mean $mz^{-\zeta}$, with $\zeta > \varepsilon - 1$ and $0 < \alpha < 1$. Take a countably stable equilibrium, as in [efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md), whose cross-sectional distribution of efficiencies is the Fréchet distribution $F(q) = e^{-\theta q^{-\zeta}}$ with $\theta = (m\Gamma(1-\alpha))^{1/(1-\alpha)}$, as in [Fréchet distribution of efficiencies](frechet-distribution-of-efficiencies.md). Let $\mathcal L$ be the cross-sectional distribution function of employment, and $\mathcal L(\cdot\mid q)$ its conditional version among entrepreneurs with efficiency $q$.

**Theorem.**

1. Among entrepreneurs with efficiency $q$, the number of actual customers is Poisson with mean $\frac m\theta q^{\alpha\zeta}$.
2. Among all entrepreneurs,

    $$\Pr(\#\text{customers} \ge n) \sim \Gamma(1-\alpha)^{-1/\alpha}n^{-1/\alpha}$$

    as $n \to \infty$.

3. If $\rho = \min\{1/\alpha,\ \zeta/(\varepsilon-1)\}$ is not an integer, then as $l \to \infty$

    $$1 - \mathcal L(l) \sim Kl^{-\rho}, \qquad 1 - \mathcal L(l\mid q) \sim K\,\frac{mq^{\alpha\zeta}}{\theta}\,(\alpha l)^{-\rho},$$

    where

    $$K = \frac{1}{1-\alpha^{\rho}}\cdot\frac{\bigl((1-\alpha)\mathbf 1_{\{(\varepsilon-1)/\zeta \ge \alpha\}} + \alpha\mathbf 1_{\{\alpha \ge (\varepsilon-1)/\zeta\}}\bigr)^{\rho}}{\Gamma(1 - \rho^{-1})^{\rho}}.$$

## Depends on

- [Efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md)
- [Random techniques and supply chains](random-techniques-and-supply-chains.md)
- [Fréchet distribution of efficiencies](frechet-distribution-of-efficiencies.md)

## Proof depends on

- [Efficiencies in stable equilibria](efficiencies-in-stable-equilibria.md)
- [Efficiency of the best of a Poisson number of techniques](efficiency-of-the-best-of-a-poisson-number-of-techniques.md)

## Proof sketch

A proof must:

- for part 1, show that each downstream technique is used when the potential customer has no better alternative, with probability $\tilde F(zq^{\alpha})$. Then thin the Poisson process of potential customers and integrate against the intensity $m\zeta z^{-\zeta-1}dz$;
- for part 2, mix the Poissons over the Fréchet $F$, and use that a Poisson mixture inherits the power-law tail of its mixing distribution;
- for part 3, derive the fixed-point equation for the Laplace–Stieltjes transform of employment, the source's equation (14). It splits labor into sales to the household and to customers. Then apply a Tauberian theorem; the source's version needs $\rho$ not to be an integer.

The page assumes that the equilibrium's cross-sectional distribution of efficiencies is this Fréchet law; the source derives it from its Proposition 3 under Assumption 2 (pages 574–575).

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 4.1, Proposition 4; Section 4.2, Proposition 5 and equation (14). Pages 576–581.
