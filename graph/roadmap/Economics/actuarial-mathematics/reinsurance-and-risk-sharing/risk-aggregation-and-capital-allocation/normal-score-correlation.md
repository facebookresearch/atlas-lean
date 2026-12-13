# Normal-score correlation of two risks

Let $X$ and $Y$ be random variables with continuous distribution functions $F_X$ and $F_Y$, and let $\Phi$ be the standard normal distribution function. Their normal scores are $U = \Phi^{-1}(F_X(X))$ and $V = \Phi^{-1}(F_Y(Y))$, and the normal-score correlation of $X$ and $Y$ is the Pearson correlation coefficient of $U$ and $V$,

$$\rho^*_{X,Y} = \frac{\operatorname{Cov}(U, V)}{\sqrt{\operatorname{Var}(U)\operatorname{Var}(V)}}.$$

It is the correlation used with the [Wang transform](wang-transform.md) to extend the capital asset pricing model to risks that are not normally distributed.

## Depends on

- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md): the normal scores use the inverse of the standard normal distribution function.
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): covariance and variance are expectations.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- S. S. Wang, "A universal framework for pricing financial and insurance risks", *ASTIN Bulletin* 32(2):213–234, 2002, <https://doi.org/10.2143/AST.32.2.1027>, Part One, printed pp. 217–218 (the paragraphs that define the new measure of correlation).
