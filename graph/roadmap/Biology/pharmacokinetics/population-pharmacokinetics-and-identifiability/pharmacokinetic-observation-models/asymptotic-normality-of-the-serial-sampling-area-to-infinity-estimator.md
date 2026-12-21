# Asymptotic normality of the serial-sampling area-to-infinity estimator

In the serial sampling design of the area-to-infinity estimator, let $n_j=n$ for every $j$, let $\ln x_{ij}$ be square-integrable for $j>K$ with variance $\tau_j^2$, and put $m_j=\mathbb E[y_{ij}]=\mathbb E[\ln x_{ij}]+c_j$ and $\lambda=-\sum_{j=K+1}^{J}u_j m_j$. Assume $\lambda>0$. If the centering is interpreted as the area of a log-linear mean tail with rate $\lambda_0$, additionally require $m_j=\alpha-\lambda_0 t_j$ on the terminal times. Then $\hat\lambda\to\lambda$ in probability, so $\hat\lambda\ne0$ with probability tending to one (on the event $\hat\lambda=0$ the estimator may be given any value), and as $n\to\infty$

$$\sqrt n\Bigl(\widehat{\mathrm{AUC}}_{0-\infty}-\sum_{j=1}^{K}w_j\mu_j-\frac{\mu_K}{\lambda}\Bigr)\xrightarrow{\ d\ }\mathcal N(0,\xi^2),$$

$$\xi^2=\sum_{j=1}^{K-1}w_j^2\sigma_j^2+\sigma_K^2\Bigl(w_K+\frac1\lambda\Bigr)^2+\frac{\mu_K^2}{\lambda^4}\sum_{j=K+1}^{J}u_j^2\tau_j^2 .$$

Proof. The vector $T_n=(\bar x_1,\dots,\bar x_K,\bar y_{K+1},\dots,\bar y_J)$ has independent coordinates, each a mean of $n$ independent identically distributed square-integrable variables, so by the multivariate central limit theorem $\sqrt n\,(T_n-\theta)$ converges in distribution to a centred Gaussian vector with covariance $\operatorname{diag}(\sigma_1^2,\dots,\sigma_K^2,\tau_{K+1}^2,\dots,\tau_J^2)$, where $\theta=(\mu_1,\dots,\mu_K,m_{K+1},\dots,m_J)$. The map $\varphi(x_1,\dots,x_K,y_{K+1},\dots,y_J)=\sum_{j<K}w_jx_j+x_K\bigl(w_K-1/\sum_{j>K}u_jy_j\bigr)$ is continuously differentiable near $\theta$ because $-\sum_{j>K}u_jm_j=\lambda>0$, and its gradient at $\theta$ is

$$\nabla\varphi(\theta)=\Bigl(w_1,\dots,w_{K-1},\ w_K+\frac1\lambda,\ \frac{\mu_K u_{K+1}}{\lambda^2},\dots,\frac{\mu_K u_J}{\lambda^2}\Bigr).$$

Since $\widehat{\mathrm{AUC}}_{0-\infty}=\varphi(T_n)$ and $\varphi(\theta)=\sum_{j\le K}w_j\mu_j+\mu_K/\lambda$, the delta method gives the Gaussian limit with variance $\nabla\varphi(\theta)^{\top}\operatorname{diag}(\dots)\,\nabla\varphi(\theta)=\xi^2$.

The centring is $\mu_K/\lambda$ with $\lambda$ defined through the means $m_j$ of the shifted logarithms; it equals the decay rate $\lambda_0$ of the mean curve when $m_j=\alpha-\lambda_0t_j$ exactly on the terminal times, because $\sum_j u_j=0$ and $\sum_j u_jt_j=1$. The paper's choice of $c_j$ makes $m_j\approx\ln\mu_j$ only approximately, and that approximation is not used here. The statement is asymptotic: the order-$1/n$ bias that the paper's correction constant targets, and finite-sample coverage of the resulting intervals, are not part of it.

## Depends on

- [Serial-sampling estimator of the area under the mean concentration curve to infinity](serial-sampling-estimator-of-the-area-to-infinity.md)

## Proof depends on

- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Delta method](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Sources

- [Estimation of AUC from 0 to Infinity in Serial Sacrifice Designs](<https://doi.org/10.1007/s10928-005-0044-0>), Section 'Asymptotic Distribution', Lemma 1, eqs. (24)-(25), proof eqs. (26)-(28); variance components eqs. (11)-(13); M. J. Wolfsegger and T. Jaki, J. Pharmacokinet. Pharmacodyn. 32 (2005) 757-766 (read in the authors' accepted manuscript, Lancaster EPrints 740). Delta-method calculation for the tail-area estimator; the exact centering here is stated in terms of the mean shifted log measurements.
