# Linear instrumental-variables model and two-stage least squares estimator

The linear instrumental-variables (IV) model identifies a structural causal slope when regressors are endogenous by using $m \ge k$ exogenous instruments relevant to the first-stage reduced form, estimated by two-stage least squares (2SLS).

A **linear IV model** for $n$ observations $(y_i, X_i, Z_i)$ in $\mathbb{R} \times \mathbb{R}^k \times \mathbb{R}^m$ ($m \ge k$) specifies the structural equation and first-stage reduced form in matrix notation ($Y \in \mathbb{R}^n$, $X \in \mathbb{R}^{n \times k}$, $Z \in \mathbb{R}^{n \times m}$):

$$
Y = X \beta_0 + \varepsilon, \qquad X = Z \Pi + V,
$$

where $\mathbb{E}[Z_i \varepsilon_i] = 0$ (instrument exogeneity), $\mathbb{E}[Z_i V_i^\top] = 0$, $Q_{ZZ} = \mathbb{E}[Z_i Z_i^\top] \succ 0$, and $\operatorname{rank}(\Pi) = k$ (instrument relevance).

Let $P_Z = Z (Z^\top Z)^{-1} Z^\top$ be the orthogonal projection onto the column space of $Z$ (assuming $Z^\top Z$ and $X^\top P_Z X$ are nonsingular). The **two-stage least squares (2SLS) estimator** is

$$
\hat{\beta}_{\mathrm{2SLS}} = \bigl(X^\top P_Z X\bigr)^{-1} X^\top P_Z Y,
$$

which equals the GMM estimator for moment function $g(W_i, \beta) = Z_i (y_i - X_i^\top \beta)$ with weighting matrix $\hat{W}_n = (Z^\top Z / n)^{-1}$.

## Depends on

- [Generalized method of moments model and estimator](../gmm-and-moment-conditions/gmm-moment-model-and-estimator.md)

## Proof depends on

None.

## Sources

- Douglas Staiger and James H. Stock, "Instrumental Variables Regression with Weak Instruments", *Econometrica* 65(3):557–586, 1997, [doi:10.2307/2171753](https://doi.org/10.2307/2171753), Section 2 (Equations (2.1)–(2.3), pp. 558–560).
- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Section 2 (pp. 1030–1034).
