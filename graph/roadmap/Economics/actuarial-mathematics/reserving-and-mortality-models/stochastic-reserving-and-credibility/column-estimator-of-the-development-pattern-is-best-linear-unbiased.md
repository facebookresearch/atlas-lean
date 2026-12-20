# The column estimator of the development pattern is best linear unbiased

In the [stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md), suppose the volumes $x_1, \dots, x_n > 0$ are known, fix a development year $k \le n$, put $m = n + 1 - k$, and let

$$\hat y_k = \frac{S_{1,k} + \dots + S_{m,k}}{x_1 + \dots + x_m}.$$

Then $\mathbb E[\hat y_k] = y_k$ and $\operatorname{Var}(\hat y_k) = s_k^2/(x_1 + \dots + x_m)$. Moreover, for all reals $a_1, \dots, a_m$ with $a_1 x_1 + \dots + a_m x_m = 1$, which is the condition for $a_1 S_{1,k} + \dots + a_m S_{m,k}$ to have mean $y_k$ for every value of $y_k$,

$$\operatorname{Var}\Bigl(\sum_{i=1}^m a_i S_{i,k}\Bigr) \ge \operatorname{Var}(\hat y_k).$$

## Depends on

- [Stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md): the increments and the assumptions (BF1)–(BF3).

## Proof depends on

- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md): the variance of $\sum_i a_i S_{i,k}$ is the sum of all covariances.
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md): by (BF1) the covariances between different increments vanish, so the variance is $\sum_i a_i^2 x_i s_k^2$ by (BF3); the mean is $y_k \sum_i a_i x_i$ by (BF2). With $X = x_1 + \dots + x_m$ and $\sum_i a_i x_i = 1$, $\sum_i x_i (a_i - 1/X)^2 = \sum_i a_i^2 x_i - 1/X$, so $\operatorname{Var}(\sum_i a_i S_{i,k})$ $= \operatorname{Var}(\hat y_k) + s_k^2 \sum_i x_i (a_i - 1/X)^2$ $\ge \operatorname{Var}(\hat y_k)$; $a_i = 1/X$ gives $\hat y_k$.

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Section 3, estimate (1) ("a best linear unbiased estimate of $y_k$"; here the linear estimators are those built from the observed increments of column $k$). The variance of $\hat y_k$ is the display $\operatorname{Var}\bigl(\sum_j S_{j,k} / \sum_j x_j\bigr)$ $= s_k^2 / \sum_j x_j$ in Section 5.
