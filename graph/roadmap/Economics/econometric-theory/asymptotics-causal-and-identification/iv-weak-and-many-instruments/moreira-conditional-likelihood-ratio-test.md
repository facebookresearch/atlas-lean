# Moreira conditional likelihood ratio test

In the Gaussian linear instrumental-variables model with one endogenous regressor, comparing the likelihood ratio statistic with quantiles of its null distribution conditional on a sufficient statistic for instrument strength yields a test with exact size whatever the strength of the instruments.

**Setting.** Consider $y_1=y_2\beta+u$ and $y_2=Z\pi+v_2$ with $Z\in\mathbb R^{n\times k}$ nonstochastic of full column rank, exogenous covariates partialled out. The reduced form is $Y=[y_1,y_2]=Z\pi a'+V$ with $a=(\beta,1)'$ and rows of $V$ i.i.d. $N(0,\Omega)$, $\Omega$ known and positive definite. For $H_0:\beta=\beta_0$ let $b_0=(1,-\beta_0)'$, $a_0=(\beta_0,1)'$ and

$$
S=\frac{(Z'Z)^{-1/2}Z'Yb_0}{\sqrt{b_0'\Omega b_0}},\qquad T=\frac{(Z'Z)^{-1/2}Z'Y\Omega^{-1}a_0}{\sqrt{a_0'\Omega^{-1}a_0}},
$$

with $Q_S=S'S$, $Q_{ST}=S'T$, $Q_T=T'T$. The likelihood ratio statistic is

$$
LR=\tfrac12\Bigl(Q_S-Q_T+\sqrt{(Q_S+Q_T)^2-4(Q_SQ_T-Q_{ST}^2)}\Bigr).
$$

**Theorem (Moreira 2003).** $S$ and $T$ are independent normal vectors with identity covariance. Under $H_0$, $S\sim N(0,I_k)$ and $T$ is a complete sufficient statistic for $\mu=(Z'Z)^{1/2}\pi$. Conditional on $Q_T=q_T$, $LR$ has the null law of

$$
\tfrac12\Bigl(\chi_1+\chi_{k-1}-q_T+\sqrt{(\chi_1+\chi_{k-1}+q_T)^2-4q_T\chi_{k-1}}\Bigr),
$$

with $\chi_1\sim\chi^2_1$ and $\chi_{k-1}\sim\chi^2_{k-1}$ independent ($\chi_{k-1}=0$ when $k=1$). Hence the test rejecting when $LR>c_\alpha(Q_T)$, the conditional $1-\alpha$ quantile, is similar: its null rejection probability equals $\alpha$ for every $\pi$. With $\Omega$ replaced by $\hat\Omega=Y'M_ZY/(n-k)$, the same test has asymptotically correct null size under strong and weak ($\pi=C/\sqrt n$) instruments if the reduced-form errors instead have i.i.d. mean-zero rows with finite fourth moments and covariance $\Omega$, $k$ is fixed, $Z'Z/n$ has a positive definite limit, and the maximal instrument leverage tends to zero.

## Depends on

- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)

## Proof depends on

None.

## Sources

- M. J. Moreira (2003). [A Conditional Likelihood Ratio Test for Structural Models](https://doi.org/10.1111/1468-0262.00438). *Econometrica* 71, 1027-1048.
