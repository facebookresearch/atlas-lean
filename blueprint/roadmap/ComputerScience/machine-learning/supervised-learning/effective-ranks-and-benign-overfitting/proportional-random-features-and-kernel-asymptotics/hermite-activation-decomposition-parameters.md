# Gaussian Hermite activation parameters for random features

In the proportional regime $n, N \asymp d$, the asymptotic risk of random-features ridge regression depends on the nonlinear activation $\sigma$ solely through its Gaussian moments $\mu_0$, $\mu_1$, and residual variance $\mu_*^2$, together with their ratio $\zeta = \mu_1 / \mu_*$.

Let $G \sim \mathcal{N}(0, 1)$ be a standard Gaussian random variable and let $\sigma : \mathbb{R} \to \mathbb{R}$ satisfy Mei–Montanari Assumption 1 (weakly differentiable with $|\sigma(u)|, |\sigma'(u)| \le c_0 e^{c_1 |u|}$ for constants $c_0, c_1 > 0$). The **activation parameters** of $\sigma$ (Mei–Montanari Assumption 1, Equations (8)–(9)) are

$$
\mu_0 = \mathbb{E}[\sigma(G)], \qquad \mu_1 = \mathbb{E}[G \sigma(G)], \qquad \mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_0^2 - \mu_1^2 \ge 0,
$$

and whenever $\mu_* > 0$, the ratio parameter is defined by

$$
\zeta = \frac{\mu_1}{\mu_*}.
$$

Under Assumption 1, the nondegeneracy condition $0 < \mu_0^2, \mu_1^2, \mu_*^2 < \infty$ ensures a well-defined nonzero ratio $\zeta \in \mathbb{R} \setminus \{0\}$ governing the proportional-limit bias and variance functions.

## Depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)

## Proof depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Assumption 1, Equations (8)–(9). <https://doi.org/10.1002/cpa.22008>
