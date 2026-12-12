# Andrews optimal kernel and bandwidth for HAC estimation

Kernel HAC covariance estimators are consistent when the bandwidth grows slower than the sample size; the quadratic spectral kernel is optimal for asymptotic mean squared error, with bandwidth growing like the fifth root of the sample size.

**Setting.** Let $V_t$ be a mean-zero fourth-order stationary vector process with summable autocovariances $\Gamma(j)$ and cumulants, and $J=\sum_{j=-\infty}^\infty\Gamma(j)$. For a kernel $k$ in the class $\mathcal{K}_1$ ($k(0)=1$, $k$ even, square integrable, continuous at $0$ and all but finitely many points), define

$$
\hat J_T=\frac{T}{T-d}\sum_{j=-T+1}^{T-1}k\Big(\frac{j}{S_T}\Big)\hat\Gamma(j),
$$

with $\hat\Gamma(j)$ sample autocovariances of estimated $\hat V_t$ from a root-T consistent $d$-dimensional parameter.

**Theorem (Andrews 1991).** (i) If $S_T\to\infty$ and $S_T^2/T\to 0$ (or $S_T/T\to 0$ when the $V_t$ are observed), then $\hat J_T\to J$ in probability. (ii) Among kernels in $\mathcal{K}_1$ with characteristic exponent $2$ that yield positive semidefinite estimates, the quadratic spectral kernel

$$
k_{QS}(x)=\frac{25}{12\pi^2x^2}\Big(\frac{\sin(6\pi x/5)}{6\pi x/5}-\cos(6\pi x/5)\Big)
$$

minimizes asymptotic truncated mean squared error. (iii) The MSE-optimal bandwidth is of order $T^{1/5}$ for the quadratic spectral and Parzen kernels and $T^{1/3}$ for Bartlett, and data-dependent plug-in bandwidths retain consistency and the optimal rates.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Decompose the error into bias, of order $S_T^{-q}$ for kernel exponent $q$, and variance, of order $S_T/T$.
- Control the effect of estimated parameters on sample autocovariances.
- Minimize the asymptotic MSE over bandwidth and over kernels via the spectral window characterization, and extend to plug-in bandwidths.

## Sources

- D. W. K. Andrews (1991), [Heteroskedasticity and Autocorrelation Consistent Covariance Matrix Estimation](https://doi.org/10.2307/2938229), Econometrica 59(3), 817-858.
