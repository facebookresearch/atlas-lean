# Each point of a Latin hypercube sample is uniform

Let $X_1, \dots, X_n$ be a [Latin hypercube sample](latin-hypercube-sample.md) of $n$ points in $[0,1)^d$. Then each $X_i$ is uniformly distributed on $[0,1)^d$. Consequently, for every integrable $f$ on $[0,1)^d$ with $\mu = \int_{[0,1]^d} f(x)\,dx$, the Latin hypercube estimate is unbiased: $\mathbb{E}\,\hat\mu_{\mathrm{LHS}} = \mu$.

## Depends on

- [Latin hypercube sample](latin-hypercube-sample.md)

## Sources

- M. D. McKay, R. J. Beckman and W. J. Conover, A comparison of three methods for selecting values of input variables in the analysis of output from a computer code, *Technometrics* 21 (1979), 239–245, <https://www.stat.cmu.edu/technometrics/70-79/VOL-21-02/v2102239.pdf>: Appendix §8.3 (p. 244), the marginal distribution of each sampled output "is easily seen to be the same as that for a randomly drawn X", from which the estimator is unbiased.
- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §3 (p. 144), the estimate "is still unbiased" under Latin hypercube sampling.
