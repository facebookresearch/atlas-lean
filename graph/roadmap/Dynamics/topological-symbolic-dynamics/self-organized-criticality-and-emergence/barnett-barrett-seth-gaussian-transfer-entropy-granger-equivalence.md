# Barnett–Barrett–Seth equivalence of Gaussian transfer entropy and Granger causality

For a jointly stationary multivariate Gaussian process $(X_t, Y_t)$ with almost surely positive-definite past conditional covariances, differential transfer entropy (in nats) from $Y$ to $X$ at lag orders $(k, \ell)$ equals exactly one half of Geweke's linear Granger causality statistic $\mathcal{F}_{Y \to X}^{(k, \ell)}$.

## Statement

Let $(X_t, Y_t)_{t \in \mathbb{Z}}$ be a jointly stationary $\mathbb{R}^{d_X} \times \mathbb{R}^{d_Y}$-valued Gaussian process ($d_X, d_Y \ge 1$), and fix integer lags $k, \ell \ge 0$ and a time $t \in \mathbb{Z}$. Write $X_{t-1}^{(k)} = (X_{t-1}, \dots, X_{t-k})$ and $Y_{t-1}^{(\ell)} = (Y_{t-1}, \dots, Y_{t-\ell})$: the observations at times $t-1, \dots, t-k$ and $t-1, \dots, t-\ell$, newest first; either history may be empty. Assume that, almost surely, the conditional covariance of $X_t$ given $X_{t-1}^{(k)}$ and the conditional covariance of $X_t$ given $(X_{t-1}^{(k)}, Y_{t-1}^{(\ell)})$ are positive definite. Write the conditional covariance matrices of $X_t$ at the observed past values

$$
\Sigma_{\mathrm{red}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)}\bigr), \qquad \Sigma_{\mathrm{full}} = \operatorname{Cov}\bigl(X_t \mid X_{t-1}^{(k)},\, Y_{t-1}^{(\ell)}\bigr).
$$

Define the differential transfer entropy (in nats) from $Y$ to $X$ as the expectation, over the joint law of both pasts, of the Kullback–Leibler divergence $D_{\mathrm{KL}}(P_{\mathrm{full}} \,\|\, P_{\mathrm{red}}) = \int \ln(dP_{\mathrm{full}}/dP_{\mathrm{red}})\, dP_{\mathrm{full}}$, where $P_{\mathrm{full}}$ is the conditional law of $X_t$ given both pasts and $P_{\mathrm{red}}$ its conditional law given the target past alone. Let $D_{\mathrm{red}}$ be the infimum, over real matrices $A$, of $\det\operatorname{Cov}(X_t - A X_{t-1}^{(k)})$, and $D_{\mathrm{full}}$ the infimum over $A$ of $\det\operatorname{Cov}(X_t - A(X_{t-1}^{(k)}, Y_{t-1}^{(\ell)}))$. Define **Geweke's linear Granger causality** from $Y$ to $X$ (in nats) by $\mathcal{F}_{Y \to X}^{(k, \ell)} = \ln(D_{\mathrm{red}}/D_{\mathrm{full}})$.

Then

$$
\mathrm{TE}_{Y \to X}^{(k, \ell)} = \frac{1}{2}\, \mathcal{F}_{Y \to X}^{(k, \ell)},
$$

almost surely $0 < \det \Sigma_{\mathrm{full}} \le \det \Sigma_{\mathrm{red}}$, and $\mathcal{F}_{Y \to X}^{(k, \ell)} \ge 0$.

Compare the discrete finite-alphabet counterpart [lagged transfer entropy and entropy upper bounds](lagged-transfer-entropy-and-entropy-bounds.md).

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
