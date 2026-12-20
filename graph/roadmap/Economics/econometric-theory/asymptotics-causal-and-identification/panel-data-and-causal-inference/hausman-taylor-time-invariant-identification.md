# Hausman-Taylor identification of time-invariant coefficients

Hausman and Taylor showed that coefficients on time-invariant regressors remain identified when some regressors are correlated with the individual effect, provided enough exogenous time-varying regressors exist to instrument the endogenous time-invariant ones through their unit means.

**Setting.** The model is $y_{it}=x_{1it}'\beta_1+x_{2it}'\beta_2+z_{1i}'\gamma_1+z_{2i}'\gamma_2+\alpha_i+u_{it}$ with $x_{1it}\in\mathbb{R}^{k_1}$, $x_{2it}\in\mathbb{R}^{k_2}$ time-varying and $z_{1i}\in\mathbb{R}^{g_1}$, $z_{2i}\in\mathbb{R}^{g_2}$ time-invariant; $T\ge 2$ fixed, $N\to\infty$. All regressors are strictly exogenous for $u_{it}$; $\mathbb{E}[x_{1is}\alpha_i]=0$ for all $s$ and $\mathbb{E}[z_{1i}\alpha_i]=0$ with $\mathbb{E}[\alpha_i]=0$, while $x_2,z_2$ may correlate with $\alpha_i$ arbitrarily; errors have the error-components covariance $\sigma_u^2I_T+\sigma_\alpha^2\iota\iota'$.

**Theorem (Hausman and Taylor 1981).** Under finite second moments and nonsingularity of the population second-moment matrix of the stacked within regressors $(\ddot x_{1it}',\ddot x_{2it}')'$, the within moments identify $(\beta_1,\beta_2)$. Using the instruments $(\ddot x_{1it},\ddot x_{2it},\bar x_{1i},z_{1i})$, the coefficients $(\gamma_1,\gamma_2)$ are identified when $k_1\ge g_2$ and

$$
\operatorname{rank}\,\mathbb{E}\Big[\begin{pmatrix}\bar x_{1i}\\ z_{1i}\end{pmatrix}\begin{pmatrix}z_{1i}' & z_{2i}'\end{pmatrix}\Big]=g_1+g_2.
$$

The instrumental-variables estimator applied to the GLS-transformed model is consistent and asymptotically normal, efficient in the class of IV estimators using these instruments, equal to the within estimator for $\beta$ when $k_1=g_2$, and more efficient than it when $k_1>g_2$.

## Expansion

- Show the within transformation removes $\alpha_i$ and $z_i$, so $\beta$ is identified from within variation.
- Verify orthogonality of $\bar x_{1i}$ and $z_{1i}$ to $\alpha_i+u_{it}$ and derive the rank and order conditions for $\gamma$.
- Derive the asymptotic distribution of the GLS-IV estimator and its efficiency within the instrument class.
- Show the just-identified case reproduces the within estimator for $\beta$.

## Depends on

- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

- [Mundlak equivalence of GLS and the within estimator](mundlak-within-gls-equivalence.md)

## Sources

- [J. A. Hausman and W. E. Taylor, Panel Data and Unobservable Individual Effects, Econometrica 49 (1981), 1377ff.](https://doi.org/10.2307/1911406)
