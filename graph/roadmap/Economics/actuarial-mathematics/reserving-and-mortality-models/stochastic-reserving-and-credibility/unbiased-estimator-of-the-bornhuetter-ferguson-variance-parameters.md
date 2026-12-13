# Unbiased estimator of the Bornhuetter–Ferguson variance parameters

In the [stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md), suppose the volumes $x_1, \dots, x_n > 0$ are known, fix $k \le n - 1$, put $m = n + 1 - k \ge 2$ and let $\hat y_k$ be the [column estimator](column-estimator-of-the-development-pattern-is-best-linear-unbiased.md). Then

$$\hat s_k^2 = \frac{1}{n - k} \sum_{i=1}^{m} \frac{\bigl(S_{i,k} - x_i \hat y_k\bigr)^2}{x_i}$$

satisfies $\mathbb E[\hat s_k^2] = s_k^2$.

## Depends on

- [Stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md): the increments and parameters.
- [The column estimator of the development pattern is best linear unbiased](column-estimator-of-the-development-pattern-is-best-linear-unbiased.md): $\hat y_k$.

## Proof depends on

The computation uses the mean and variance of $\hat y_k$ from the column-estimator page listed above. With $X = x_1 + \dots + x_m$, $\sum_i (S_{i,k} - x_i y_k) = X(\hat y_k - y_k)$, so expanding $S_{i,k} - x_i\hat y_k = (S_{i,k} - x_i y_k) - x_i(\hat y_k - y_k)$ gives

$$\sum_{i=1}^m \frac{(S_{i,k} - x_i\hat y_k)^2}{x_i} = \sum_{i=1}^m \frac{(S_{i,k} - x_i y_k)^2}{x_i} - X(\hat y_k - y_k)^2.$$

By (BF2)–(BF3) each term of the first sum has mean $s_k^2$, and $\mathbb E[X(\hat y_k - y_k)^2] = X \operatorname{Var}(\hat y_k)$ $= s_k^2$. So the expectation is $(m - 1)s_k^2 = (n - k)s_k^2$.

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Section 3, estimate (2).
