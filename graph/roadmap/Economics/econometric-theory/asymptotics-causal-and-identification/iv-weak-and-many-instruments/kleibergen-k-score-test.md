# Kleibergen K (score) test robust to weak instruments

In the linear instrumental-variables model, Kleibergen's K statistic projects the restricted structural residual onto an instrument direction that is independent of it under the null, giving a chi-square limit with as many degrees of freedom as structural parameters, whatever the instrument strength.

**Setting.** Consider $y=Y\beta+\varepsilon$ and $Y=Z\Pi+V$ with $Y\in\mathbb R^{n\times m}$ endogenous, $Z\in\mathbb R^{n\times k}$ nonstochastic of full column rank $k\ge m$, exogenous covariates partialled out, rows $(\varepsilon_i,V_i')$ i.i.d. with mean zero, finite fourth moments and positive definite covariance, and $n^{-1}Z'Z\to Q_{ZZ}$ positive definite with $k,m$ fixed and $\max_i Z_i'(Z'Z)^{-1}Z_i\to0$, where $Z_i$ is row $i$ transposed. For $H_0:\beta=\beta_0$ set $\varepsilon(\beta_0)=y-Y\beta_0$, $\hat\sigma_{\varepsilon\varepsilon}=\varepsilon(\beta_0)'M_Z\varepsilon(\beta_0)/(n-k)$, $\hat\sigma_{\varepsilon V}=\varepsilon(\beta_0)'M_ZY/(n-k)$ and

$$
\tilde\Pi(\beta_0)=(Z'Z)^{-1}Z'\Bigl[Y-\varepsilon(\beta_0)\frac{\hat\sigma_{\varepsilon V}}{\hat\sigma_{\varepsilon\varepsilon}}\Bigr],\qquad K(\beta_0)=\frac{\varepsilon(\beta_0)'P_{Z\tilde\Pi(\beta_0)}\varepsilon(\beta_0)}{\hat\sigma_{\varepsilon\varepsilon}} .
$$

**Theorem (Kleibergen 2002).** Under $H_0$, if either $\Pi$ is fixed with full column rank or $\Pi=C/\sqrt n$ for a fixed $C$ (including $C=0$), then

$$
K(\beta_0)\xrightarrow{d}\chi^2_m .
$$

The key step is that $n^{-1/2}Z'\varepsilon(\beta_0)$ and $\sqrt n\,\tilde\Pi(\beta_0)$ are asymptotically independent under $H_0$. Unlike the Anderson–Rubin statistic, whose limit is $\chi^2_k$, the degrees of freedom do not grow with the number of instruments.

## Depends on

- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)

## Proof depends on

None.

## Sources

- F. Kleibergen (2002). [Pivotal Statistics for Testing Structural Parameters in Instrumental Variables Regression](https://doi.org/10.1111/1468-0262.00353). *Econometrica* 70, 1781-1803.
