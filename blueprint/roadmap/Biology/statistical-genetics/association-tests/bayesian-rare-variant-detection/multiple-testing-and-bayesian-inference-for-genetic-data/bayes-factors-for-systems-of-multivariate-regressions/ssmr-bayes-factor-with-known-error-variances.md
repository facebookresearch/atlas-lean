# SSMR Bayes factor with known error variances

This page concerns the Bayes factor that compares a normal prior on the genetic effects of a system of simultaneous multivariate linear regressions with the null model of no genetic effect, when the error variance matrices of all subgroups are known.

**Model.** A system of simultaneous multivariate linear regressions (SSMR) describes $s$ non-overlapping subgroups (e.g. cohorts in a meta-analysis), each with $n_i$ subjects and the same $r$ responses (e.g. expression in $r$ tissues) and $p$ explanatory variables of interest (genotypes):

$$Y_i = X_{c,i} B_{c,i} + X_{g,i} B_{g,i} + E_i, \qquad E_i \sim \mathrm{MN}(0, I, \Sigma_i), \qquad i = 1, \dots, s,$$

with controlled covariates $X_{c,i}$ (including the intercept) and independent errors across subgroups. Here $Y_i$ is the $n_i \times r$ matrix of responses, $X_{g,i}$ ($n_i \times p$) holds the explanatory variables of interest, $X_{c,i}$ ($n_i \times q_i$) holds the $q_i$ controlled covariates, $B_{g,i}$ ($p \times r$) and $B_{c,i}$ ($q_i \times r$) are their regression coefficients, and $E_i$ is the $n_i \times r$ matrix of errors whose rows are independent $\mathrm{N}(0, \Sigma_i)$ vectors, which is what $E_i \sim \mathrm{MN}(0, I, \Sigma_i)$ means. The $r \times r$ matrices $\Sigma_i$ are the error variances. Stack the genetic effects into $\beta_g = (\mathrm{vec}(B_{g,1}'), \dots, \mathrm{vec}(B_{g,s}'))$, where $\mathrm{vec}$ stacks the columns of a matrix and $'$ denotes transpose, with prior $\beta_g \sim \mathcal{N}(0, W_g)$ for a positive definite matrix $W_g$, and give the controlled coefficients $\beta_c$ a normal prior $\mathcal{N}(0, \Psi_c)$ whose precision $\Psi_c^{-1}$ tends to zero. Let $\hat\beta_g$ be the maximum likelihood estimate of $\beta_g$ with variance $V_g = \operatorname{Var}(\hat\beta_g)$; it is given by

$$V_g^{-1} = \bigoplus_{i=1}^s \Big[\big(X_{g,i}'X_{g,i} - X_{g,i}'X_{c,i}(X_{c,i}'X_{c,i})^{-1}X_{c,i}'X_{g,i}\big) \otimes \Sigma_i^{-1}\Big],$$

where $\otimes$ is the Kronecker product and $\bigoplus$ the direct sum of matrices. Write $\mathcal{Y} = \{Y_1, \dots, Y_s\}$ and $\mathcal{X} = \{X_1, \dots, X_s\}$ with $X_i = (X_{c,i}\ X_{g,i})$. The Bayes factor $\mathrm{BF}(W_g)$ of the model with prior covariance $W_g$ against $H_0: \beta_g = 0$ is the limit of the marginal-likelihood ratio $P(\mathcal{Y} \mid \mathcal{X}, W_g) / P(\mathcal{Y} \mid \mathcal{X}, H_0)$ as the controlled-coefficient prior becomes flat ($\Psi_c^{-1} \to 0$). Below, $I$ is the identity matrix and $|\cdot|$ the determinant.

**Lemma.** (Known error variances.) If all $\Sigma_i$ are known,

$$\mathrm{BF}(W_g) = \big|I + V_g^{-1}W_g\big|^{-1/2} \exp\Big(\frac12\, \hat\beta_g' V_g^{-1}\big[W_g (I + V_g^{-1}W_g)^{-1}\big] V_g^{-1}\hat\beta_g\Big).$$

## Expansion

With the controlled covariates profiled out under a flat prior, the likelihood depends on $\beta_g$ only through the Gaussian kernel of $\hat\beta_g \sim \mathcal{N}(\beta_g, V_g)$; integrating against $\mathcal{N}(0, W_g)$ gives the ratio of $\mathcal{N}(0, V_g + W_g)$ to $\mathcal{N}(0, V_g)$ densities at $\hat\beta_g$, which is the stated formula. The exponent is half a weighted Wald-type statistic, connecting the Bayes factor to frequentist tests and to the BIC.

## Sources

- X. Wen, "Bayesian model selection in complex linear systems, as illustrated in genetic association studies", *Biometrics* 70 (2014), 73–83, <https://doi.org/10.1111/biom.12112>; preprint arXiv:1309.0837 (2013), Section 4.1.1, Lemma 1, <https://doi.org/10.48550/arXiv.1309.0837>.
