# Asymptotic variance of Latin hypercube sampling

For each $n \ge 1$ let $\hat\mu_n = \frac1n \sum_{i=1}^n f(X_{in})$ be the [Latin hypercube estimate](latin-hypercube-sample.md) from a Latin hypercube sample $X_{1n}, \dots, X_{nn}$ of $n$ points in $[0,1)^d$, where $f$ is square integrable on $[0,1)^d$ with $\mu = \int_{[0,1]^d} f(x)\,dx$. Let $f_{\mathrm{add}}(x) = \mu + \sum_{j=1}^d f_{\{j\}}(x_j)$ be the additive part of $f$, with main effects $f_{\{j\}}(x_j) = \int (f(x) - \mu)\,dx_{-j}$ from the [functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md), and let $e = f - f_{\mathrm{add}}$ be the residual from additivity. Then, as $n \to \infty$,

$$\operatorname{Var}(\hat\mu_n) = \frac1n \int_{[0,1]^d} e(x)^2\,dx + o\!\left(\frac1n\right).$$

Plain Monte Carlo with $n$ independent uniform points has variance $\frac1n \int (f - \mu)^2$. Stein interprets the asymptotic formula as filtering out the additive component: Latin hypercube sampling helps most when $f$ is nearly additive.

## Depends on

- [Latin hypercube sample](latin-hypercube-sample.md)
- [Functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md)

## Proof depends on

- [Variance of the Latin hypercube estimate](variance-of-the-latin-hypercube-estimate.md)
- [Covariance of two points of a Latin hypercube sample](covariance-of-two-latin-hypercube-sample-points.md)
- [Functional ANOVA decomposition](../../../Probability/moments/functional-anova-decomposition.md)

## Sources

- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §3, the best additive fit (5)–(6) and Corollary 1 with the variance formula (7), and the interpretation that follows it (pp. 144–145); Appendix A (p. 149), where Corollary 1 is obtained by applying Theorem 1 to equation (3). The [published correction](https://www.stat.cmu.edu/technometrics/90-00/vol-32-03/v3203367.pdf), *Technometrics* 32 (1990), 367, concerns only the proof of Theorem 2 and says that none of the other results are affected.
