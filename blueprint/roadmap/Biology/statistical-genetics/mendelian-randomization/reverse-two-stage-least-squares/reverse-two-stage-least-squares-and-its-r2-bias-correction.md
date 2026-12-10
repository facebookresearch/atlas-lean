# Reverse two-stage least squares and its $R^2$ bias correction

**Model.** Let $X \in \mathbb{R}$ be an exposure (e.g. gene expression), $Y \in \mathbb{R}$ an outcome and $Z \in \mathbb{R}^p$ genetic instruments (SNPs). Two independent samples are observed: $\mathbb{D}_1 = (x_1, Z_1)$ of size $n_1$ and $\mathbb{D}_2 = (y_2, Z_2)$ of size $n_2$, with $p$ fixed and typically $n_2 \gg n_1$, all variables standardised. The structural model is

$$x = Z\beta + \varepsilon, \qquad y = x\,\theta + \xi,$$

with mean-zero normal errors $\varepsilon, \xi$ whose pair $(\varepsilon, \xi)$ is independent of $Z$ (the two errors may be correlated with each other through confounding), the same model holding in both samples. The causal effect is $\theta$.

**Reverse 2SLS (r2SLS).** Since $y_2 = Z_2\beta\theta + \varepsilon\theta + \xi$, regress $y_2$ on $Z_2$ by OLS to get $\widetilde{\beta\theta}$, predict the outcome in sample 1 as $\hat y_1 = Z_1\widetilde{\beta\theta}$, and regress the observed exposure-sample data on it through the working model $\hat y_1 = x_1\theta + \text{error}$:

$$\hat\theta = \frac{x_1^{\top}\hat y_1}{x_1^{\top}x_1}.$$

**Decomposition (Eq. 4).** Writing $x_1 = Z_1\beta + \varepsilon$,

$$\hat\theta = \theta - \theta\,\frac{\varepsilon^{\top}\varepsilon}{x_1^{\top}x_1} - \theta\,\frac{(Z_1\beta)^{\top}\varepsilon}{x_1^{\top}x_1} + \frac{x_1^{\top}Z_1(\widetilde{\beta\theta} - \beta\theta)}{x_1^{\top}x_1}.$$

Hence $\hat\theta$ is unbiased under $H_0 : \theta = 0$, and for $\theta \ne 0$ its bias comes from the factor $\kappa = \varepsilon^{\top}\varepsilon / x_1^{\top}x_1$, the unexplained fraction of stage-1 variance, which is approximately $1 - R^2$ with $R^2$ the population stage-1 coefficient of determination of $x$ on $Z$.

**Corrected estimator.** $\tilde\theta = \hat\theta/(1 - \kappa)$, with $1 - \kappa$ estimated by the no-intercept, uncentered adjusted $R^2$ of the stage-1 regression (degrees of freedom $n_1$ and $n_1 - p$). As $n_1, n_2 \to \infty$, in probability, $\kappa \to 1 - R^2$, $\hat\theta \to \theta R^2$, the adjusted $R^2$ tends to $R^2$, and both $\tilde\theta$ and its adjusted-$R^2$ version tend to $\theta$; each of the two, centred at $\theta$ and divided by $\sqrt{v}$ with $v = \big(\operatorname{Var}(\theta\varepsilon + \xi)/n_2 + \theta^2\operatorname{Var}(\varepsilon)/n_1\big)/R^2$, converges in distribution to $N(0, 1)$.

The page assumes that each instrument coordinate has a finite fourth moment, that the instrument second-moment matrix is positive definite, that both error variances and the population $R^2$ are positive, that $n_1 > p$ and $n_2 > p$ with both sample sizes tending to infinity at any relative rate, and that $\hat\theta$ is integrable at every sample size.

## Sources

- L. Fang, W. Pan, "A Modification to Two-Stage Least Squares With Genetic Applications", Statistics in Medicine (2025), Section 2, Eqs. (1)–(4) and (7) and Theorem 1, <https://doi.org/10.1002/sim.70308>, PMCID PMC12593333.
