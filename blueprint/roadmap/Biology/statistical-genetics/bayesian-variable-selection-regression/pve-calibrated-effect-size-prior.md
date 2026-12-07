# Prior on effect size calibrated by the proportion of variance explained

In a linear regression with centered covariates $X=(x_{\cdot1},\dots,x_{\cdot p})\in\mathbb{R}^{n\times p}$, inclusion indicators $\gamma\in\{0,1\}^p$, residual precision $\tau>0$, and coefficients $\beta$ ($\beta_{-\gamma}\mid\gamma\sim\delta_0$), let $s_j=\frac1n\sum_{i=1}^nx_{ij}^2$ be the variance of covariate $j$. The variance of the genetic predictor relative to the residual variance and the proportion of variance explained (PVE) are

$$V(\beta,\tau)=\frac1n\sum_{i=1}^n\bigl[(X\beta)_i\bigr]^2\tau,\qquad \mathrm{PVE}(\beta,\tau)=\frac{V(\beta,\tau)}{1+V(\beta,\tau)}.$$

Under $\beta_\gamma\mid\tau,\gamma\sim N(0,(\sigma_a^2/\tau)I)$,

$$v(\gamma,\sigma_a):=E\bigl[V(\beta,\tau)\mid\gamma,\sigma_a,\tau\bigr]=\sigma_a^2\sum_{j:\gamma_j=1}s_j .$$

Set $h(\gamma,\sigma_a)=v/(1+v)$ and give $h$ a $U(0,1)$ prior independent of $\gamma$. This induces the prior on $\sigma_a$ given $\gamma$

$$\sigma_a^2(h,\gamma)=\frac{h}{1-h}\,\frac1{\sum_{j:\gamma_j=1}s_j}\qquad\Bigl(\textstyle\sum_{j:\gamma_j=1}s_j>0\Bigr),$$

so a larger total included variance $\sum_{j:\gamma_j=1}s_j$ gives a smaller per-effect variance. The induced variable $Z=h/(1-h)$ has density $f(z)=(1+z)^{-2}$ on $(0,\infty)$, survival function $\Pr(Z>t)=(1+t)^{-1}$ for $t\ge0$, and infinite mean.

## Sources

- Y. Guan, M. Stephens, *Bayesian variable selection regression for genome-wide association studies and other large-scale problems*, The Annals of Applied Statistics 5 (2011), 1780–1815, <https://doi.org/10.1214/11-AOAS455>. Section 2.1, equations (2.9)–(2.13), and Section 3.2.
