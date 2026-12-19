# Robinson Gaussian semiparametric (local Whittle) estimation of long memory

The local Whittle estimator of the memory parameter, using a slowly growing band of low-frequency periodogram ordinates, is consistent and asymptotically normal with variance one quarter divided by the bandwidth, without Gaussianity.

**Setting.** Let $X_t$ be stationary with spectral density $f(\lambda)\sim G\lambda^{-2d}$ as $\lambda\to 0^+$, $G\in(0,\infty)$, $d\in(-1/2,1/2)$. Let $I(\lambda_j)$ be the periodogram at Fourier frequencies $\lambda_j=2\pi j/n$ and, for $m=m_n$,

$$
R(d)=\log\Big(\frac{1}{m}\sum_{j=1}^m\lambda_j^{2d}I(\lambda_j)\Big)-\frac{2d}{m}\sum_{j=1}^m\log\lambda_j,
$$

and $\hat d=\arg\min_{d\in[\Delta_1,\Delta_2]}R(d)$ with $-1/2<\Delta_1<d<\Delta_2<1/2$, where $d$ here denotes the true memory parameter.

**Theorem (Robinson 1995).** If $X_t$ is a linear process in martingale-difference innovations with constant conditional variance, and $m\to\infty$, $m/n\to 0$, then $\hat d\to d$ in probability. If moreover $f(\lambda)=G\lambda^{-2d}(1+O(\lambda^\beta))$ for some $\beta\in(0,2]$, the innovations have bounded fourth moments, and $m^{1+2\beta}(\log m)^2/n^{2\beta}\to 0$ together with $1/m+m/n\to 0$, then

$$
\sqrt{m}(\hat d-d)\xrightarrow{d}N(0,1/4).
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Show uniform convergence of the concentrated objective over the parameter interval, handling the region near the lower boundary separately.
- Approximate normalized periodogram ordinates by those of the innovations using the linear representation.
- Expand the score around $d$ and apply a martingale central limit theorem to the weighted sum of normalized periodogram ordinates, giving variance $1/4$.

## Sources

- P. M. Robinson (1995), [Gaussian Semiparametric Estimation of Long Range Dependence](https://doi.org/10.1214/aos/1176324317), The Annals of Statistics 23(5), 1630-1661.
