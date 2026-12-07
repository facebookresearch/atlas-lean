# Laplace approximation of the SSMR Bayes factor

This page concerns the Bayes factor of a system of simultaneous multivariate linear regressions when the error variance matrices are unknown and carry inverse-Wishart priors, and how Laplace's method approximates it in closed form and how accurate that approximation is.

**Model.** A system of simultaneous multivariate linear regressions (SSMR) describes $s$ non-overlapping subgroups, each with $n_i$ subjects and the same $r$ responses and $p$ explanatory variables of interest:

$$Y_i = X_{c,i} B_{c,i} + X_{g,i} B_{g,i} + E_i, \qquad E_i \sim \mathrm{MN}(0, I, \Sigma_i), \qquad i = 1, \dots, s,$$

with controlled covariates $X_{c,i}$ (including the intercept) and independent errors across subgroups. Here $Y_i$ is the $n_i \times r$ matrix of responses, $X_{g,i}$ ($n_i \times p$) holds the explanatory variables of interest, $X_{c,i}$ ($n_i \times q_i$) the controlled covariates, $B_{g,i}$ and $B_{c,i}$ are their coefficient matrices, and the rows of $E_i$ are independent $\mathrm{N}(0, \Sigma_i)$ vectors; the $r \times r$ matrices $\Sigma_i$ are the error variances. Stack the genetic effects into $\beta_g = (\mathrm{vec}(B_{g,1}'), \dots, \mathrm{vec}(B_{g,s}'))$ ($\mathrm{vec}$ stacks columns, $'$ is transpose) with prior $\beta_g \sim \mathcal{N}(0, W_g)$, where $W_g$ is positive definite and may depend on the $\Sigma_i$ (as in a scale-invariant prior), and give the controlled coefficients a normal prior whose precision tends to zero. Let $\hat\beta_g$ be the maximum likelihood estimate of $\beta_g$ with variance $V_g = \operatorname{Var}(\hat\beta_g)$, given by

$$V_g^{-1} = \bigoplus_{i=1}^s \Big[\big(X_{g,i}'X_{g,i} - X_{g,i}'X_{c,i}(X_{c,i}'X_{c,i})^{-1}X_{c,i}'X_{g,i}\big) \otimes \Sigma_i^{-1}\Big],$$

with $\otimes$ the Kronecker product and $\bigoplus$ the direct sum. The Bayes factor $\mathrm{BF}(W_g)$ of the model with prior covariance $W_g$ against $H_0: \beta_g = 0$ is the limit of the marginal-likelihood ratio as the controlled-coefficient prior becomes flat. The formula of [SSMR Bayes factor with known error variances](ssmr-bayes-factor-with-known-error-variances.md) is

$$\big|I + V_g^{-1}W_g\big|^{-1/2} \exp\Big(\frac12\, \hat\beta_g' V_g^{-1}\big[W_g (I + V_g^{-1}W_g)^{-1}\big] V_g^{-1}\hat\beta_g\Big),$$

with $I$ the identity and $|\cdot|$ the determinant. Each $\Sigma_i$ has an inverse-Wishart prior $\mathrm{IW}(\nu_i, H_i)$ with scalar $\nu_i > 0$ and positive-definite $r \times r$ matrix $H_i$ (the source writes $\mathrm{IW}_r(\nu_i H_i, m_i)$ with $\nu_i = m_i - q_i - r - 1$). The residual MLEs are $\hat\Sigma_i = \frac{1}{n_i}(Y_i - X_i\hat B_i)'(Y_i - X_i\hat B_i)$ under the alternative model, with $X_i = (X_{c,i}\ X_{g,i})$ and $\hat B_i$ the least-squares coefficients, and $\tilde\Sigma_i = \frac{1}{n_i}(Y_i - X_{c,i}\tilde B_i)'(Y_i - X_{c,i}\tilde B_i)$ under the null model, with $\tilde B_i$ the least-squares coefficients when $\beta_g = 0$. Write $\alpha = (\alpha_1, \dots, \alpha_s)$. A factor $1 + O(n_i^{-1})$ differs from 1 by at most a constant times $1/n_i$ as $n_i$ grows.

**Proposition.** (Unknown error variances.) With inverse-Wishart priors $\Sigma_i \sim \mathrm{IW}(\nu_i, H_i)$, Laplace's method gives the approximation $\mathrm{ABF}(W_g, \alpha)$ obtained by substituting into the same formula, in $V_g$ and (when it depends on them) $W_g$, the shrinkage estimates

$$\check\Sigma_i = \frac{\nu_i}{n_i + \nu_i} H_i + \frac{n_i}{n_i + \nu_i}\big[\alpha_i \hat\Sigma_i + (1 - \alpha_i)\tilde\Sigma_i\big],$$

where $\hat\Sigma_i$, $\tilde\Sigma_i$ are the residual MLEs under the alternative and null models and $\alpha_i \in [0,1]$. Then

$$\mathrm{BF}(W_g) = \mathrm{ABF}(W_g, \alpha) \prod_{i=1}^s \big(1 + O(n_i^{-1})\big).$$

## Depends on

- [SSMR Bayes factor with known error variances](ssmr-bayes-factor-with-known-error-variances.md)

## Proof depends on

- [SSMR Bayes factor with known error variances](ssmr-bayes-factor-with-known-error-variances.md)

## Sources

- X. Wen, "Bayesian model selection in complex linear systems, as illustrated in genetic association studies", *Biometrics* 70 (2014), 73–83, <https://doi.org/10.1111/biom.12112>; preprint arXiv:1309.0837 (2013), Section 4.1.2, Proposition 1, <https://doi.org/10.48550/arXiv.1309.0837>.
