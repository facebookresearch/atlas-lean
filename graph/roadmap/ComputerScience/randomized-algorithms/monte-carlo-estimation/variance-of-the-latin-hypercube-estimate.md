# Variance of the Latin hypercube estimate

Let $n \ge 2$, let $X_1, \dots, X_n$ be a [Latin hypercube sample](latin-hypercube-sample.md) of $n$ points in $[0,1)^d$, and let $f$ be square integrable on $[0,1)^d$. Then

$$\operatorname{Var}(\hat\mu_{\mathrm{LHS}}) = \frac1n \operatorname{Var} f(U) + \frac{n-1}{n} \operatorname{Cov}\bigl(f(X_1), f(X_2)\bigr),$$

where $U$ is uniformly distributed on $[0,1)^d$. In particular the Latin hypercube estimate has smaller variance than the mean of $n$ independent uniform points exactly when $\operatorname{Cov}(f(X_1), f(X_2)) < 0$.

## Depends on

- [Latin hypercube sample](latin-hypercube-sample.md)

## Proof depends on

- [Each point of a Latin hypercube sample is uniform](latin-hypercube-sample-points-are-uniform.md)

## Sources

- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §3, equation (3) and the remark after it (p. 144), citing McKay, Beckman and Conover (1979, p. 245).
- M. D. McKay, R. J. Beckman and W. J. Conover, A comparison of three methods for selecting values of input variables in the analysis of output from a computer code, *Technometrics* 21 (1979), 239–245, <https://www.stat.cmu.edu/technometrics/70-79/VOL-21-02/v2102239.pdf>: Appendix §8.3 (pp. 244–245), $\operatorname{Var}(T_L) = \operatorname{Var}(T_R) + \frac{N-1}{N}\operatorname{Cov}(\mu_1, \mu_2)$ for the means $\mu_1, \mu_2$ of two cells with no cell coordinate in common.
