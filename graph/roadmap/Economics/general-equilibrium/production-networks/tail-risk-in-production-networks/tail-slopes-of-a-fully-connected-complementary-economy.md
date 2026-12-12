# Tail slopes of a fully connected complementary economy

Take the [nested CES production network economy](nested-ces-production-network-economy.md) with $\sigma_i < 1$ and $A_{i,j} > 0$ for all $i, j$. For $\theta \in \mathbb{R}^N$ let $\theta_{\min} = \min_i \theta_i$, let $\varphi(\theta)$ solve the recursion of [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md), let $\lambda(\theta) = -\beta^{\top}\varphi(\theta)$, and let $\gamma^L_i$ be the left-tail centrality of [left-tail and right-tail centrality](tail-centralities.md).

**Theorem.** For every $\theta$ and every unit $i$,

$$\varphi_i(\theta) = -\theta_i - \frac{\alpha}{1 - \alpha}\theta_{\min}, \qquad \lambda(\theta) = \beta^{\top}\theta + \frac{\alpha}{1 - \alpha}\theta_{\min},$$

and $\gamma^L_i = \beta_i + \alpha/(1 - \alpha)$.

**Proof.** Every $S_i$ is the set of all units, so the recursion reads $\varphi_i = -\theta_i + \alpha\max_j\varphi_j$. Put $c = \alpha/(1 - \alpha)$ and $\psi_i = -\theta_i - c\,\theta_{\min}$. Then

$$\max_j\psi_j = -\theta_{\min} - c\,\theta_{\min} = -\frac{\theta_{\min}}{1 - \alpha},$$

so

$$-\theta_i + \alpha\max_j\psi_j = -\theta_i - c\,\theta_{\min} = \psi_i.$$

By uniqueness, $\varphi(\theta) = \psi$, and since $\sum_i\beta_i = 1$,

$$\lambda(\theta) = -\beta^{\top}\psi = \beta^{\top}\theta + c\,\theta_{\min}.$$

The vector $-e_i$ has minimum $-1$, so by [tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md),

$$\gamma^L_i = -\lambda(-e_i) = \beta_i + c.$$

∎

## Depends on

- [Nested CES production network economy](nested-ces-production-network-economy.md)
- [Left-tail and right-tail centrality](tail-centralities.md)

## Proof depends on

- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)
- [Tail centralities are slopes of GDP asymptotes](tail-centralities-are-slopes-of-gdp-asymptotes.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 5.1.3, Example 1, equations (22)–(23) and the tail centrality stated after them. Locators are to the published article: page 2103.
