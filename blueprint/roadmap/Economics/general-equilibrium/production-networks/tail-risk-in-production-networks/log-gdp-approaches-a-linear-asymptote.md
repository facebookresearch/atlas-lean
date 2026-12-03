# Log GDP approaches a linear asymptote

In the setting of [log prices approach linear asymptotes](log-prices-approach-linear-asymptotes.md), let $\mathrm{gdp}(z) = -\beta^{\top}p(z)$ be log real GDP: nominal GDP, which equals the wage $1$, deflated by the consumer price index $\prod_iP_i^{\beta_i}$. Let $\lambda(\theta) = -\beta^{\top}\varphi(\theta)$.

**Theorem.** For every $\theta \in \mathbb{R}^N$,

$$\lim_{t\to\infty}\bigl|\mathrm{gdp}(\theta t) - \bigl(-\beta^{\top}\mu(\theta) + \lambda(\theta)\,t\bigr)\bigr| = 0.$$

If $\sigma_i = 1$ for every $i$, then $\lambda(\theta) = \beta^{\top}(I - \alpha A)^{-1}\theta$, where $A = (A_{i,j})$.

**Proof.** By definition,

$$\mathrm{gdp}(\theta t) - \bigl(-\beta^{\top}\mu(\theta) + \lambda(\theta)t\bigr) = -\sum_i\beta_i\bigl(p_i(\theta t) - \mu_i(\theta) - \varphi_i(\theta)t\bigr).$$

Its absolute value is at most

$$\sum_i\beta_i\bigl|p_i(\theta t) - \mu_i(\theta) - \varphi_i(\theta)t\bigr|.$$

This tends to $0$ by [log prices approach linear asymptotes](log-prices-approach-linear-asymptotes.md), since $\beta_i \ge 0$.

If every $\sigma_i = 1$, the recursion of [the tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md) reads $\varphi = -\theta + \alpha A\varphi$. Each row of $\alpha A$ is nonnegative and sums to $\alpha < 1$, so $I - \alpha A$ is invertible, $\varphi = -(I - \alpha A)^{-1}\theta$, and $\lambda(\theta) = \beta^{\top}(I - \alpha A)^{-1}\theta$. ∎

## Depends on

- [Log prices approach linear asymptotes](log-prices-approach-linear-asymptotes.md)

## Proof depends on

- [Log prices approach linear asymptotes](log-prices-approach-linear-asymptotes.md)
- [The tail-network recursion has a unique solution](tail-network-recursion-has-a-unique-solution.md)

## Sources

- I. Dew-Becker, "Tail risk in production networks", *Econometrica* 91(6):2089–2123, 2023, <https://doi.org/10.3982/ECTA21064>: Section 2.1, equation (4), and Section 3.2, Theorem 1 with equations (9)–(10). Locators are to NBER Working Paper 30479 (September 2022), whose text was read, by PDF page; the published numbering was not checked. Pages 10 and 13.
