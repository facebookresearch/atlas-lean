# Variance of Latin hypercube sampling

This node is still to be broken down. It covers Latin hypercube sampling and its asymptotic variance.

**Definition.** For integers $d, n \ge 1$, a *Latin hypercube sample* of $n$ points in $[0,1)^d$ is

$$X_{ij} = \frac{\pi_j(i - 1) + U_{ij}}{n}, \qquad 1 \le i \le n,\ 1 \le j \le d,$$

where $\pi_1, \dots, \pi_d$ are uniformly random permutations of $\{0, 1, \dots, n-1\}$, the $U_{ij}$ are uniform on $[0, 1)$, and all the $\pi_j$ and $U_{ij}$ are independent. Each coordinate is stratified: for every $j$ and every $a \in \{0, \dots, n-1\}$ exactly one of the points has $X_{ij} \in [a/n, (a+1)/n)$. The estimate of $\mu = \int_{[0,1]^d} f(x)\,dx$ is $\hat\mu_{\mathrm{LHS}} = \frac1n \sum_{i=1}^n f(X_i)$.

**Theorem.**

1. Each point $X_i$ is uniformly distributed on $[0,1)^d$, so $\mathbb{E}\,\hat\mu_{\mathrm{LHS}} = \mu$ whenever $f$ is integrable.
2. (Stein.) If $\int f^2 < \infty$, then

    $$\operatorname{Var}(\hat\mu_{\mathrm{LHS}}) = \frac1n \int_{[0,1]^d} e(x)^2\,dx + o\!\left(\frac1n\right) \qquad (n \to \infty),$$

    where $e = f - f_{\mathrm{add}}$ is the residual from additivity and $f_{\mathrm{add}}(x) = \mu + \sum_{j=1}^d f_{\{j\}}(x_j)$ is the additive part of $f$, with main effects $f_{\{j\}}(x_j) = \int (f(x) - \mu)\,dx_{-j}$ from the [functional ANOVA decomposition](../../../../Probability/moments/functional-anova-decomposition.md).

Plain Monte Carlo with $n$ independent uniform points has variance $\frac1n \int (f - \mu)^2$. Stein interprets the asymptotic formula above as filtering out the additive component: Latin hypercube sampling helps most when $f$ is nearly additive.

## Expansion

A good expansion has: a definition page for the Latin hypercube sample with its stratification property; the uniformity of each point and resulting unbiasedness (McKay, Beckman and Conover, §8.3); and Stein's variance expansion, Corollary 1, obtained from his covariance expansion in Theorem 1 and Appendix A. A separate central limit theorem needs a correct proof: Stein's published correction withdraws the proof of his Theorem 2, while leaving the variance results unchanged.

## Depends on

- [Functional ANOVA decomposition](../../../../Probability/moments/functional-anova-decomposition.md)

## Proof depends on

- [Functional ANOVA decomposition](../../../../Probability/moments/functional-anova-decomposition.md)

## Sources

- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §2, the construction (2) and stratification of each margin (p. 144); §3, unbiasedness, Theorem 1, the best additive fit (5)–(6), and Corollary 1, the variance formula (7) (pp. 144–145); Appendix A (pp. 148–150). The [published correction](https://www.stat.cmu.edu/technometrics/90-00/vol-32-03/v3203367.pdf), *Technometrics* 32 (1990), 367, concerns only the proof of Theorem 2, not these variance results.
- M. D. McKay, R. J. Beckman and W. J. Conover, A comparison of three methods for selecting values of input variables in the analysis of output from a computer code, *Technometrics* 21 (1979), 239–245, <https://www.stat.cmu.edu/technometrics/70-79/VOL-21-02/v2102239.pdf>: §2 (Latin hypercube sampling) and Appendix §8.3 (p. 244), each sample point has the distribution of a randomly drawn input and the estimator is unbiased.
