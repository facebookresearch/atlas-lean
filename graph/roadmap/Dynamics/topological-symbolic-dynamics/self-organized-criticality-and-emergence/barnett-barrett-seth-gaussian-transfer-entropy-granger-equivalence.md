# Barnett–Barrett–Seth equivalence of Gaussian transfer entropy and Granger causality

For a jointly stationary multivariate Gaussian process $(X_t, Y_t)$ with strictly positive-definite past conditional covariances, differential transfer entropy (in nats) from $Y$ to $X$ at lag orders $(k, \ell)$ equals exactly one half of Geweke's linear Granger causality statistic $\mathcal{F}_{Y \to X}^{(k, \ell)}$.

## Statement

Let $(X_t, Y_t)_{t \in \mathbb{Z}}$ be a jointly stationary $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y}$-valued Gaussian process ($d_X, d_Y \ge 1$), and fix integer lags $k, \ell \ge 1$. Write $X_{t-1}^{(k)} = (X_{t-1}, \dots, X_{t-k})$ and $Y_{t-1}^{(\ell)} = (Y_{t-1}, \dots, Y_{t-\ell})$. Assume the joint covariance matrix of $(X_t, X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ is strictly positive definite, so that the conditional Gaussian innovation covariance matrices

$$
\Sigma_{\mathrm{red}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)}\bigr), \qquad \Sigma_{\mathrm{full}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)},\, Y_{t-1}^{(\ell)}\bigr)
$$

are symmetric strictly positive definite ($\det \Sigma_{\mathrm{red}} \ge \det \Sigma_{\mathrm{full}} > 0$). Define **Geweke's linear Granger causality** from $Y$ to $X$ (in nats) by

$$
\mathcal{F}_{Y \to X}^{(k, \ell)} = \ln \frac{\det \Sigma_{\mathrm{red}}}{\det \Sigma_{\mathrm{full}}} \ge 0.
$$

Then the differential transfer entropy (conditional mutual information in nats, natural logarithm) satisfies the exact identity

$$
\mathrm{TE}_{Y \to X}^{(k, \ell)} = h\bigl(X_t \mid X_{t-1}^{(k)}\bigr) - h\bigl(X_t \mid X_{t-1}^{(k)},\, Y_{t-1}^{(\ell)}\bigr) = \frac{1}{2} \ln \frac{\det \Sigma_{\mathrm{red}}}{\det \Sigma_{\mathrm{full}}} = \frac{1}{2}\, \mathcal{F}_{Y \to X}^{(k, \ell)}.
$$

In particular, for jointly Gaussian variables, $\mathrm{TE}_{Y \to X}^{(k, \ell)} = 0$ if and only if $\mathcal{F}_{Y \to X}^{(k, \ell)} = 0$. Compare the discrete finite-alphabet counterpart [lagged transfer entropy and entropy upper bounds](lagged-transfer-entropy-and-entropy-bounds.md).

## Remarks

The source's claims beyond the statement above. (equivalently, the linear regression coefficients of $X_t$ on $Y_{t-1}^{(\ell)}$ given $X_{t-1}^{(k)}$ vanish)

## Proof idea

For any jointly Gaussian vector $(U, V)$ with nonsingular covariance, the conditional distribution of $U$ given $V = v$ is Gaussian with mean linear in $v$ and constant Schur-complement covariance matrix $\Sigma_{U \mid V}$, independent of $v$. Its conditional differential entropy (in nats) is therefore

$$
h(U \mid V) = \frac{1}{2} \ln\bigl((2\pi e)^{d_U} \det \Sigma_{U \mid V}\bigr).
$$

Applying this formula first to $U = X_t, V = X_{t-1}^{(k)}$ and then to $U = X_t, V = (X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ cancels the $(2\pi e)^{d_X}$ factor identically and gives

$$
\mathrm{TE}_{Y \to X}^{(k, \ell)} = \frac{1}{2}\ln\bigl((2\pi e)^{d_X} \det\Sigma_{\mathrm{red}}\bigr) - \frac{1}{2}\ln\bigl((2\pi e)^{d_X} \det\Sigma_{\mathrm{full}}\bigr) = \frac{1}{2}\ln\frac{\det\Sigma_{\mathrm{red}}}{\det\Sigma_{\mathrm{full}}} = \frac{1}{2}\mathcal{F}_{Y \to X}^{(k, \ell)}.
$$

## Expansion

Statement prerequisites:

- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md)

Proof prerequisites:

- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md)

## Sources

- L. Barnett, A. B. Barrett, and A. K. Seth, ["Granger causality and transfer entropy are equivalent for Gaussian variables"](https://doi.org/10.1103/PhysRevLett.103.238701), *Physical Review Letters* 103 (2009), no. 23, 238701, Equations (8)–(13) (central equivalence $\mathcal{F} = 2\,\mathcal{T}$ in Equation (13)).
- J. Geweke, ["Measurement of linear dependence and feedback between multiple time series"](https://doi.org/10.1080/01621459.1982.10477803), *Journal of the American Statistical Association* 77 (1982), no. 378, 304–313, Section 2.
