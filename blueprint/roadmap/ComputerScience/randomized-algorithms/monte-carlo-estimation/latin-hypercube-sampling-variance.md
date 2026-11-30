# Variance of Latin hypercube sampling

This node is still to be broken down. It covers Latin hypercube sampling and its asymptotic variance.

**Definition.** For integers $d, n \ge 1$, a *Latin hypercube sample* of $n$ points in $[0,1)^d$ is

$$X_{ij} = \frac{\pi_j(i - 1) + U_{ij}}{n}, \qquad 1 \le i \le n,\ 1 \le j \le d,$$

where $\pi_1, \dots, \pi_d$ are uniformly random permutations of $\{0, 1, \dots, n-1\}$, the $U_{ij}$ are uniform on $[0, 1)$, and all the $\pi_j$ and $U_{ij}$ are independent. Each coordinate is stratified: for every $j$ and every $a \in \{0, \dots, n-1\}$ exactly one of the points has $X_{ij} \in [a/n, (a+1)/n)$. The estimate of $\mu = \int_{[0,1]^d} f(x)\,dx$ is $\hat\mu_{\mathrm{LHS}} = \frac1n \sum_{i=1}^n f(X_i)$.

**Theorem.**

1. Each point $X_i$ is uniformly distributed on $[0,1)^d$, so $\mathbb{E}\,\hat\mu_{\mathrm{LHS}} = \mu$ whenever $f$ is integrable.
2. (Stein.) If $\int f^2 < \infty$, then

    $$\operatorname{Var}(\hat\mu_{\mathrm{LHS}}) = \frac1n \int_{[0,1]^d} e(x)^2\,dx + o\!\left(\frac1n\right) \qquad (n \to \infty),$$

    where $e = f - f_{\mathrm{add}}$ is the residual from additivity and $f_{\mathrm{add}}(x) = \mu + \sum_{j=1}^d f_{\{j\}}(x_j)$ is the additive part of $f$, with main effects $f_{\{j\}}(x_j) = \int (f(x) - \mu)\,dx_{-j}$ from the [functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md).

Plain Monte Carlo with $n$ independent uniform points has variance $\frac1n \int (f - \mu)^2$, which by the ANOVA decomposition exceeds the leading term above by $\frac1n \sum_j \int f_{\{j\}}^2$. So Latin hypercube sampling removes the variance of the additive part asymptotically and helps most when $f$ is nearly additive.

## Expansion

A good expansion has: a definition page for the Latin hypercube sample with its stratification property; the uniformity of each point (the source's Theorem 10.1, an elementary computation conditioning on $\pi_j(i-1)$), with unbiasedness as a corollary; and Stein's variance expansion, whose proof the source attributes to M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, which an expansion must open for its locators. The source also records a central limit theorem (Loh, 1996) and moment comparisons with independent sampling (Owen, 1992), candidates for further pages.

## Depends on

- [Functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md)

## Proof depends on

- [Functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md)

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 10 (Advanced variance reduction), <https://artowen.su.domains/mc/Ch-var-adv.pdf>: §10.3 (Latin hypercube sampling), the construction (10.6), the stratification property (10.7), Theorem 10.1 (each $X_i \sim U[0,1)^d$) with its proof, the additive approximation and residual $e = f - f_{\mathrm{add}}$, and Proposition 10.1 (Stein's variance formula, proof cited to Stein, 1987).
