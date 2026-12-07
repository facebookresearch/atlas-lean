# Bayes factor limit for singular SSMR priors

This page concerns the Bayes factor of a system of simultaneous multivariate linear regressions when the prior covariance of the genetic effects is singular, as when some effects are set to zero, and asks whether the limit used to define it exists.

**Model.** A system of simultaneous multivariate linear regressions (SSMR) describes $s$ non-overlapping subgroups, each with $n_i$ subjects and the same $r$ responses and $p$ explanatory variables of interest:

$$Y_i = X_{c,i} B_{c,i} + X_{g,i} B_{g,i} + E_i, \qquad E_i \sim \mathrm{MN}(0, I, \Sigma_i), \qquad i = 1, \dots, s,$$

with controlled covariates $X_{c,i}$ (including the intercept) and independent errors across subgroups. Here $Y_i$ is the $n_i \times r$ matrix of responses, $X_{g,i}$ ($n_i \times p$) holds the explanatory variables of interest, $X_{c,i}$ the controlled covariates, $B_{g,i}$ and $B_{c,i}$ are their coefficient matrices, and the rows of $E_i$ are independent $\mathrm{N}(0, \Sigma_i)$ vectors, with $r \times r$ error variances $\Sigma_i$ that are either known or given inverse-Wishart priors. Stack the genetic effects into $\beta_g = (\mathrm{vec}(B_{g,1}'), \dots, \mathrm{vec}(B_{g,s}'))$ ($\mathrm{vec}$ stacks columns, $'$ is transpose) with prior $\beta_g \sim \mathcal{N}(0, W_g)$, and give the controlled coefficients $\beta_c$ a normal prior $\mathcal{N}(0, \Psi_c)$ whose precision $\Psi_c^{-1}$ tends to zero. Write $\mathcal{Y} = \{Y_1, \dots, Y_s\}$ and $\mathcal{X} = \{X_1, \dots, X_s\}$ with $X_i = (X_{c,i}\ X_{g,i})$. For positive definite $W_g$, the Bayes factor of the model with prior covariance $W_g$ against $H_0: \beta_g = 0$ is the limit of the marginal-likelihood ratio as the controlled-coefficient prior becomes flat:

$$\mathrm{BF}(W_g) = \lim_{\Psi_c^{-1} \to 0} \frac{P(\mathcal{Y} \mid \mathcal{X}, W_g)}{P(\mathcal{Y} \mid \mathcal{X}, H_0)}.$$

For a positive semidefinite $W_g$ and $\lambda > 0$, the matrix $W_g + \lambda I$, with $I$ the identity, is positive definite, so $\mathrm{BF}(W_g + \lambda I)$ is defined as above.

**Proposition.** Let $W_g$ be positive semidefinite. Then the Bayes factor $\mathrm{BF}(W_g)$ is well defined: for singular $W_g$ it is defined as the limit of the Bayes factors for $W_g + \lambda I$ as $\lambda \to 0$, which always exists.

## Expansion

Choosing $W_g$ with structured zeros or rank deficiencies encodes which tissues or cohorts carry an effect, so model selection over configurations $\xi(\beta_g)$ of zero and non-zero entries of $\beta_g$ reduces to comparing closed-form Bayes factors, e.g. for tissue-specific eQTL mapping.

## Sources

- X. Wen, "Bayesian model selection in complex linear systems, as illustrated in genetic association studies", *Biometrics* 70 (2014), 73–83, <https://doi.org/10.1111/biom.12112>; preprint arXiv:1309.0837 (2013), Section 4.1.3, Proposition 2, <https://doi.org/10.48550/arXiv.1309.0837>.
