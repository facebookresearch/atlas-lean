# Multivariate Laplace prior as a normal scale mixture

Let $T \ge 1$ be the number of traits and $\Sigma$ a $T \times T$ positive definite scale matrix. The zero-mean multivariate Laplace (MLAP) distribution on $\mathbb{R}^T$ has density

$$p(\beta \mid \Sigma) = \frac{T\,\Gamma(T/2)}{|\Sigma|^{1/2}\,\pi^{T/2}\,\Gamma(1+T)\,2^{1+T}}\,\exp\!\left(-\tfrac12\sqrt{\beta^\top\Sigma^{-1}\beta}\right).$$

**Statement.**

1. If $v^2 \sim \mathrm{Gamma}\big(\text{shape } \tfrac{T+1}{2},\ \text{rate } \tfrac18\big)$ and $\beta \mid v^2 \sim N_T(0, v^2\Sigma)$, then $\beta$ has the MLAP density above.
2. $\mathbb{E}[\beta] = 0$ and $\operatorname{Var}(\beta \mid \Sigma) = 4(T+1)\,\Sigma$.
3. For $T = 1$ the density is $\frac{1}{2\sqrt{4\Sigma}}\exp\!\big(-|\beta|/\sqrt{4\Sigma}\big)$, the double-exponential (Laplace) law with variance $8\Sigma$, the prior of the single-trait Bayesian LASSO.

The density has contours $\beta^\top\Sigma^{-1}\beta = \text{const}$ (elliptical) and a cusp at the origin, so a marker's vector of effects across traits is shrunk toward zero jointly, more strongly when its Mahalanobis distance from the origin is small. Assigning independent MLAP priors to the effect vectors of all markers defines the multiple-trait Bayesian LASSO.

## Sources

- D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled analysis and prediction of complex traits", Genetics 214 (2020), section "Multivariate Laplace prior distribution for marker effects", Equations (7)–(13), <https://doi.org/10.1534/genetics.119.302934> (PMC7017027).
