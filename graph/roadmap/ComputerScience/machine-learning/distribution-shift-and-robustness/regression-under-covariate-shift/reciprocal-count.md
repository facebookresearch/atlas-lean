# Reciprocal of a sum of binomial counts

Let $n,m$ be positive integers and $0<p,q<1$. Let $U$ and $V$ on the same probability space
have binomial laws with trial counts and success probabilities $(n,p)$ and $(m,q)$ respectively.
Then

$$
\mathbb E\!\left[\frac{\mathbf 1_{\{U+V>0\}}}{U+V}\right]\le \frac{4}{np+mq},
$$

where the random variable inside the expectation takes the value zero when both counts vanish.

## Depends on

- [Binomial kernel](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/binomial-kernel.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, Appendix A.7, Lemma 6 and its proof.
