# SBayesR: multiple-regression likelihood on summary statistics with a BayesR mixture prior

Let $y = X\beta + \varepsilon$ with $y \in \mathbb R^n$ centred, $X$ an $n\times p$ genotype matrix ($p \ge 1$) with centred columns $x_j$, and $\varepsilon \sim N(0, \sigma_\varepsilon^2 I_n)$, $\sigma_\varepsilon^2 > 0$. Let $D = \operatorname{diag}(x_1^\top x_1,\dots,x_p^\top x_p)$ (assumed positive), $b = D^{-1}X^\top y$ the vector of marginal least-squares estimates and $B = D^{-1/2}X^\top X D^{-1/2}$ the LD correlation matrix, which is positive semidefinite.

**Summary-statistic likelihood.** Multiplying the regression by $D^{-1}X^\top$ gives $b = D^{-1/2}BD^{1/2}\beta + D^{-1}X^\top\varepsilon$, hence

$$b \mid \beta \sim N\!\left(D^{-1/2}BD^{1/2}\beta,\; D^{-1/2}BD^{-1/2}\sigma_\varepsilon^2\right).$$

Without individual data, $B$ is replaced by a reference-panel estimate $\hat B$, positive semidefinite with unit diagonal, and $D$ by $\hat D = \operatorname{diag}\{1/[\hat\sigma^2(b_j) + b_j^2/n_j]\}$, built from each marginal estimate $b_j$, its standard error $\hat\sigma(b_j)$ and its sample size $n_j \ge 1$, assuming $\hat\sigma^2(b_j) + b_j^2/n_j > 0$; the same likelihood is also formed with $\hat D = \operatorname{diag}(n_1,\dots,n_p)$, and for standardized genotypes $D = nI$ and $B = X^\top X/n$.

**BayesR prior.** Independently over markers,

$$\beta_j \mid \pi, \sigma_\beta^2 \sim \sum_{c=1}^{C}\pi_c\, N(0, \gamma_c\sigma_\beta^2), \qquad \gamma_1 = 0,$$

a finite mixture with a point mass at zero, fixed weights $\pi_c \ge 0$ with $\sum_c \pi_c = 1$ and prespecified variance multipliers $\gamma_c \ge 0$ (default $\gamma = (0, 0.01, 0.1, 1)$), with scaled inverse-$\chi^2$ priors with positive degrees of freedom and scales on $\sigma_\beta^2$ and $\sigma_\varepsilon^2$. For the exact likelihood and both reference likelihoods, for almost every $b$ under the prior predictive, the joint posterior of $(\beta, \sigma_\beta^2, \sigma_\varepsilon^2)$ is the normalized likelihood times prior, its $\beta$-marginal is the target $p(\beta \mid b, D, B)$, and the full-conditional Gibbs update of each $\beta_j$, of $\sigma_\beta^2$ and of $\sigma_\varepsilon^2$ preserves the posterior and keeps the other coordinates. SNP heritability is tracked as $h^2_{\mathrm{SNP}} = \sigma_g^2/(\sigma_g^2 + \sigma_\varepsilon^2)$ with $\sigma_g^2$ the sample variance of $X\beta$ (divisor $n-1$) at each state, so $0 \le h^2_{\mathrm{SNP}} < 1$ when $\sigma_\varepsilon^2 > 0$.

## Sources

- L. R. Lloyd-Jones, J. Zeng, J. Sidorenko et al., "Improved polygenic prediction by Bayesian multiple regression on summary statistics", Nature Communications (2019), Methods ("SBayesR model overview", Equations 1–10, and "Reference LD matrix construction"), <https://doi.org/10.1038/s41467-019-12653-0> (PMC6841727).
