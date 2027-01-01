# Newey–West HAC covariance matrix estimator consistency theorem

**Theorem (Newey and West).** Let $\hat S_m$ be the Bartlett (Newey–West) HAC estimator with lag truncation $m$, built from $\hat h_t = h(z_t, \hat\theta)$, $t = 1, \dots, n$.

1. **Positive semidefiniteness.** For every sample, every $n \ge 1$ and every integer lag truncation $m \ge 0$, the matrix $\hat S_m$ is symmetric positive semidefinite.

2. **Consistency.** Suppose that $\{h_t\}$, with $h_t = h(z_t, \theta_0)$, is covariance stationary with mean zero, autocovariances $\Gamma_j$ and long-run variance $S = \sum_{j \in \mathbb{Z}} \Gamma_j$, and that

    - $\{z_t\}$ is $\alpha$-mixing of size $-2r/(r-1)$ for some $r \gt 1$, or $\phi$-mixing of size $-2r/(2r-1)$ for some $r \ge 1$, and $\sup_t \mathbb{E}\lVert h_t \rVert^{4r} \lt \infty$ for the same $r$;
    - $\hat\theta - \theta_0 = O_p(n^{-1/2})$, the map $\theta \mapsto h(z_t, \theta)$ is continuously differentiable on a neighborhood $N$ of $\theta_0$, and $\sup_t \mathbb{E}\big[\sup_{\theta \in N} \lVert \partial h(z_t, \theta) / \partial \theta^\top \rVert^2\big] \lt \infty$;
    - the lag truncation satisfies $m = m(n) \to \infty$ and $m(n) = o(n^{1/4})$.

    Then

    $$
    \hat S_m \xrightarrow{p} S .
    $$

## Depends on

- [Long-run variance](long-run-variance.md)
- [Strong and uniform mixing coefficients](../../../Probability/central-limit-theorems/functional-clt-for-strong-mixing-sequences/strong-and-uniform-mixing-coefficients.md)
- [Bartlett (Newey–West) HAC estimator](bartlett-newey-west-hac-estimator.md)

## Proof depends on

None.

## Expansion

- **Positive semidefiniteness by a sum of squares.** Set $\hat h_t = 0$ for $t \notin \{1, \dots, n\}$, which agrees with $\hat\Omega_j = 0$ for $j \ge n$, and define the window sums $w_s = \sum_{t=s-m}^{s} \hat h_t$ for $s = 1, \dots, n+m$. A pair $(t, t+j)$ with $0 \le j \le m$ lies in exactly $m + 1 - j$ windows, so for every $m \ge 0$

    $$
    \hat S_m = \frac{1}{n(m+1)} \sum_{s=1}^{n+m} w_s w_s^\top ,
    $$

    which is a nonnegative combination of positive semidefinite matrices of rank at most one. Equivalently, the Bartlett weights are the Fourier coefficients of the nonnegative Fejér kernel.
- **Infeasible estimator.** Let $\tilde S_m$ be the same estimator built from the true $h_t$. Decompose $\tilde S_m - S$ into a bias term $\sum_{|j| \le m} (1 - \frac{|j|}{m+1})(1-|j|/n)\Gamma_j - S$, which tends to zero by absolute summability of the autocovariances and dominated convergence as $m \to \infty$, and a stochastic term whose variance is bounded by a constant times $m^2/n$, using moment and mixing inequalities for the products $h_t h_{t-j}^\top$.
- **Estimation effect.** A mean-value expansion of $\hat h_t$ around $\theta_0$ bounds each $\lVert \hat\Omega_j - \tilde\Omega_j \rVert$ by $O_p(n^{-1/2})$ times averages of $\lVert h_t \rVert \lVert \partial h_s/\partial\theta^\top \rVert$ and $\lVert \partial h_t/\partial\theta^\top \rVert^2$ terms that are bounded in probability uniformly in $j$; summing over $m + 1$ lags gives a total error of order $O_p(m n^{-1/2})$, which vanishes under the bandwidth condition.
- **Intended sub-pages.** *Sum-of-squares representation of the Bartlett estimator* (item 1), *Consistency of the infeasible Bartlett estimator under mixing*, and *Estimation effect in the Bartlett estimator*.

## Remarks

- Item 1 is Newey and West (1987, Theorem 1), and item 2 is Newey and West (1987, Theorem 2).
- In the generalized method of moments setting of Newey and West (1987), $\hat S_m$ estimates the long-run variance of the moment conditions that enters the asymptotic covariance matrix of the estimator, without a parametric model for heteroskedasticity or autocorrelation.
- Andrews (1991) extends the consistency theory to HAC estimators with general kernels and data-dependent bandwidths.

## Sources

- Whitney K. Newey and Kenneth D. West, *A Simple, Positive Semi-Definite, Heteroskedasticity and Autocorrelation Consistent Covariance Matrix*, *Econometrica* 55(3):703–708, 1987, [doi:10.2307/1913610](https://doi.org/10.2307/1913610).
- Donald W. K. Andrews, *Heteroskedasticity and Autocorrelation Consistent Covariance Matrix Estimation*, *Econometrica* 59(3):817–858, 1991, [doi:10.2307/2938229](https://doi.org/10.2307/2938229).
