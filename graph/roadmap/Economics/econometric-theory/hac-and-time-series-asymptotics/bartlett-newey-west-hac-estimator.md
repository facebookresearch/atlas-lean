# Bartlett (Newey–West) HAC estimator

Let $\hat h_1, \dots, \hat h_n$ be vectors in $\mathbb{R}^k$; in a moment-condition model with moment function $h$ and an estimator $\hat\theta$, they are $\hat h_t = h(z_t, \hat\theta)$. The **sample autocovariances** are

$$
\hat\Omega_j = \frac{1}{n}\sum_{t=j+1}^{n} \hat h_t \hat h_{t-j}^\top \quad (0 \le j \lt n), \qquad \hat\Omega_j = 0 \quad (j \ge n).
$$

For an integer lag truncation $m \ge 0$, the **Bartlett-kernel (Newey–West) heteroskedasticity and autocorrelation consistent (HAC) estimator** is

$$
\hat S_m = \hat\Omega_0 + \sum_{j=1}^{m} \left(1 - \frac{j}{m+1}\right)\left(\hat\Omega_j + \hat\Omega_j^\top\right).
$$

## Depends on

None.

## Sources

- Whitney K. Newey and Kenneth D. West, "A Simple, Positive Semi-Definite, Heteroskedasticity and Autocorrelation Consistent Covariance Matrix", *Econometrica* 55(3):703–708, 1987, [doi:10.2307/1913610](https://doi.org/10.2307/1913610).
