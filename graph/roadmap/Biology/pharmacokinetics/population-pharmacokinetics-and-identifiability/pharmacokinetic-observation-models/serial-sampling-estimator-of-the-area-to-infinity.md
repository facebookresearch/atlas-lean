# Serial-sampling estimator of the area under the mean concentration curve to infinity

Fix sampling times $0=t_1<t_2<\dots<t_J$ and an integer $K$ with $2\le K\le J-2$. In a serial sampling design every subject contributes exactly one measurement: at time $t_j$ there are $n_j\ge1$ subjects, all subjects are distinct and mutually independent, and $x_{ij}>0$ ($1\le i\le n_j$) is the concentration measured on subject $i$ at time $t_j$. Within each time point the $x_{ij}$ are identically distributed with mean $\mu_j$ and finite variance $\sigma_j^2$. Write $\bar x_j=n_j^{-1}\sum_{i}x_{ij}$.

The linear trapezoidal weights on $t_1,\dots,t_K$ are

$$w_1=\tfrac12(t_2-t_1),\qquad w_j=\tfrac12(t_{j+1}-t_{j-1})\quad(2\le j\le K-1),\qquad w_K=\tfrac12(t_K-t_{K-1}).$$

For the terminal times $j=K+1,\dots,J$ put $y_{ij}=\ln x_{ij}+c_j$ with deterministic constants $c_j$, and $\bar y_j=n_j^{-1}\sum_i y_{ij}$. With $\bar t$ the mean of $t_{K+1},\dots,t_J$, $a_j=t_j-\bar t$ and $u_j=a_j\big/\sum_{l=K+1}^{J}a_l^2$, the terminal rate estimate is minus the least-squares slope of $\bar y_j$ against $t_j$:

$$\hat\lambda=-\sum_{j=K+1}^{J}u_j\,\bar y_j .$$

When $\hat\lambda\ne0$ the serial-sampling estimator of the area to infinity is

$$\widehat{\mathrm{AUC}}_{0-\infty}=\sum_{j=1}^{K}w_j\,\bar x_j+\frac{\bar x_K}{\hat\lambda}=\sum_{j=1}^{K-1}w_j\,\bar x_j+\bar x_K\Bigl(w_K+\frac{1}{\hat\lambda}\Bigr).$$

Assuming finite expectations of the terminal log measurements and $\lambda>0$, the population counterpart is $\mathrm{AUC}_{0-\infty}=\sum_{j=1}^{K}w_j\mu_j+\mu_K/\lambda$ with $\lambda=-\sum_{j=K+1}^{J}u_j\,\mathbb E[y_{ij}]$. The first sum is the trapezoidal area of the mean curve on $[t_1,t_K]$, and for $\lambda>0$ the term $\mu_K/\lambda=\int_{t_K}^{\infty}\mu_K e^{-\lambda(t-t_K)}\,dt$ is the area of a single-exponential tail. The early sample means and the terminal slope estimate use disjoint independent groups. The trapezoidal term and the tail term need not be independent: they share the mean at $t_K$. Wolfsegger and Jaki take $c_j=\sigma_j^2/(2\mu_j^2)$, so that $\mathbb E[y_{ij}]$ approximates $\ln\mu_j$, and also consider subtracting a bias-correction constant; neither choice enters the definition above. This estimates area under a population mean curve, not area under an individual trajectory.

## Depends on

- [Expectation of a sample mean with a common mean](../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/integral-sample-mean.md)

## Sources

- [Estimation of AUC from 0 to Infinity in Serial Sacrifice Designs](<https://doi.org/10.1007/s10928-005-0044-0>), Sections 'Area Estimation' and 'Elimination Rate', eqs. (1)-(7); estimator eq. (3) without the correction beta of eq. (15); M. J. Wolfsegger and T. Jaki, J. Pharmacokinet. Pharmacodyn. 32 (2005) 757-766 (locators read in the authors' accepted manuscript, Lancaster EPrints 740). Trapezoidal area plus an exponential tail; slope estimation from disjoint later sampling groups.
