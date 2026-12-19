# Gelman–Rubin variance estimate

For $m\ge 2$ chains with $n\ge 2$ retained real observations each, write $x_{ij}$ for observation $j$ of chain $i$ ($1\le i\le m$, $1\le j\le n$). Define the chain means $\bar x_{i\cdot}$, grand mean $\bar x_{\cdot\cdot}$ and chain variances $s_i^2$ by

$$\bar x_{i\cdot}=\frac1n\sum_{j=1}^n x_{ij},\qquad \bar x_{\cdot\cdot}=\frac1m\sum_{i=1}^m \bar x_{i\cdot},\qquad s_i^2=\frac1{n-1}\sum_{j=1}^n(x_{ij}-\bar x_{i\cdot})^2.$$

The within-chain mean square $W$ and between-chain mean square $B$ are

$$W=\frac1m\sum_{i=1}^m s_i^2,\qquad B=\frac{n}{m-1}\sum_{i=1}^m(\bar x_{i\cdot}-\bar x_{\cdot\cdot})^2.$$

The estimate of the target variance is

$$\widehat\sigma^2=\frac{n-1}{n}W+\frac Bn.$$

## Depends on

- [Sample mean of the first N terms of a sequence](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)
- [Unbiased sample covariance matrix](../../../../../Probability/linear-models-multivariate/principal-component-analysis/sample-cov.md)

## Proof depends on

None.

## Sources

- A. Gelman and D. B. Rubin, [*Inference from Iterative Simulation Using Multiple Sequences*](https://sites.stat.columbia.edu/gelman/research/published/itsim.pdf), Statistical Science 7 (1992), 457–472 (published article, Gelman’s Columbia copy), §2.2, pp. 460–461, steps 1–4 and (3) for the means, mean squares and estimate; §3.3, p. 463, (9)–(10) for the chain variances.
