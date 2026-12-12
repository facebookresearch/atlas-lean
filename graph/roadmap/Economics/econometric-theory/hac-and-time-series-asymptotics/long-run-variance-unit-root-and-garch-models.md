# Long-Run Variance, Unit-Root and GARCH Models

**Autocovariances and long-run variance.** Let $\{h_t\}_{t \in \mathbb{Z}}$ be a covariance-stationary sequence in $\mathbb{R}^k$ with mean zero and autocovariance matrices $\Gamma_j = \mathbb{E}[h_t h_{t-j}^\top]$, so that $\Gamma_{-j} = \Gamma_j^\top$. When $\sum_{j \in \mathbb{Z}} \lVert \Gamma_j \rVert \lt \infty$, the **long-run variance** of $\{h_t\}$ is

$$
S = \sum_{j=-\infty}^{\infty} \Gamma_j = \Gamma_0 + \sum_{j=1}^{\infty} \left(\Gamma_j + \Gamma_j^\top\right) = \lim_{n \to \infty} \operatorname{Var}\!\left(\frac{1}{\sqrt{n}} \sum_{t=1}^{n} h_t\right),
$$

which equals $2\pi$ times the spectral density matrix of $\{h_t\}$ at frequency zero. For a scalar, possibly nonstationary sequence $\{u_t\}$ with partial sums $S_n = \sum_{t=1}^n u_t$, the long-run variance and the average variance are

$$
\sigma^2 = \lim_{n \to \infty} \frac{1}{n}\mathbb{E}\big[S_n^2\big], \qquad \sigma_u^2 = \lim_{n \to \infty} \frac{1}{n}\sum_{t=1}^{n} \mathbb{E}\big[u_t^2\big],
$$

whenever the limits exist.

**HAC estimator.** In a moment-condition model with $h_t = h(z_t, \theta_0)$ and an estimator $\hat\theta$, set $\hat h_t = h(z_t, \hat\theta)$ and $\hat\Omega_j = \frac{1}{n}\sum_{t=j+1}^{n} \hat h_t \hat h_{t-j}^\top$ for $0 \le j \lt n$. The Bartlett-kernel (Newey–West) estimator of $S$ with lag truncation $m$ is

$$
\hat S_m = \hat\Omega_0 + \sum_{j=1}^{m} \left(1 - \frac{j}{m+1}\right)\left(\hat\Omega_j + \hat\Omega_j^\top\right).
$$

**Brownian motion and the functional CLT.** A standard Brownian motion $W = \{W(r)\}_{r \in [0,1]}$ is a continuous Gaussian process with $W(0) = 0$, independent increments and $W(r) - W(s) \sim \mathcal{N}(0, r - s)$ for $s \le r$. A sequence $\{u_t\}$ satisfies a functional central limit theorem when the partial-sum process $X_n(r) = n^{-1/2} S_{\lfloor nr \rfloor}$ converges weakly in the Skorokhod space $D[0,1]$ to $\sigma W$.

**Unit-root autoregression.** The first-order autoregression with a unit root is

$$
y_t = \rho\, y_{t-1} + u_t, \qquad \rho = 1, \qquad t = 1, \dots, n,
$$

with initial value $y_0 = 0$ (or any fixed initial value), so that $y_t = S_t$ is the partial sum of the innovations. The least-squares estimator and its $t$-statistic for $\rho = 1$ are

$$
\hat\rho = \frac{\sum_{t=1}^{n} y_{t-1} y_t}{\sum_{t=1}^{n} y_{t-1}^2}, \qquad t_{\hat\rho} = \frac{\hat\rho - 1}{s\left(\sum_{t=1}^{n} y_{t-1}^2\right)^{-1/2}}, \qquad s^2 = \frac{1}{n}\sum_{t=1}^{n}\left(y_t - \hat\rho\, y_{t-1}\right)^2 .
$$

**ARCH and GARCH processes.** Let $\{z_t\}$ be independent and identically distributed with $\mathbb{E}[z_t] = 0$ and $\mathbb{E}[z_t^2] = 1$. A **GARCH$(p,q)$** process is a sequence $\{\varepsilon_t\}$ satisfying

$$
\varepsilon_t = \sigma_t z_t, \qquad \sigma_t^2 = \omega + \sum_{i=1}^{q} \alpha_i \varepsilon_{t-i}^2 + \sum_{j=1}^{p} \beta_j \sigma_{t-j}^2,
$$

with $\omega \gt 0$, $\alpha_i \ge 0$ and $\beta_j \ge 0$. The case $p = 0$ is the **ARCH$(q)$** process. A solution is **nonanticipative** when $\varepsilon_t$ is a measurable function of $\{z_s : s \le t\}$. Write $A(1) = \sum_{i=1}^{q} \alpha_i$ and $B(1) = \sum_{j=1}^{p} \beta_j$.

## Depends on

None.

## Sources

- Whitney K. Newey and Kenneth D. West, "A Simple, Positive Semi-Definite, Heteroskedasticity and Autocorrelation Consistent Covariance Matrix", *Econometrica* 55(3):703–708, 1987, [doi:10.2307/1913610](https://doi.org/10.2307/1913610).
- P. C. B. Phillips, "Time Series Regression with a Unit Root", *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
- Tim Bollerslev, "Generalized autoregressive conditional heteroskedasticity", *Journal of Econometrics* 31(3):307–327, 1986, [doi:10.1016/0304-4076(86)90063-1](https://doi.org/10.1016/0304-4076(86)90063-1).
