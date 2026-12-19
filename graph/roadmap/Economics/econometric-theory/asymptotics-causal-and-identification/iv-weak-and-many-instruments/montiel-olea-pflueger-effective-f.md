# Montiel Olea-Pflueger effective F test for weak instruments

With one endogenous regressor and heteroskedastic, autocorrelated or clustered errors, the Nagar bias of 2SLS and LIML relative to a worst-case benchmark is bounded by a function of the effective first-stage F statistic, which gives a robust test for weak instruments.

**Setting.** Consider $y=Y\beta+u$ and $Y=Z\pi+v$ with scalar endogenous $Y$, $Z\in\mathbb R^{n\times K}$ normalized so that $Z'Z/n=I_K$, exogenous covariates partialled out, and weak-instrument asymptotics $\pi=C/\sqrt n$. Assume $n^{-1/2}(Z'u,Z'v)$ is asymptotically normal with covariance blocks $W_1$, $W_{12}$, $W_2$ allowing heteroskedasticity, autocorrelation or clustering, with $W_1$, $W_2$ positive definite and $\hat W_2\xrightarrow{p}W_2$. The effective first-stage statistic is

$$
F_{\mathrm{eff}}=\frac{Y'P_ZY}{\operatorname{tr}(\hat W_2)},
$$

which equals the standard first-stage $F$ statistic when $W_2$ is proportional to $I_K$.

**Theorem (Montiel Olea and Pflueger 2013).** Under weak-instrument asymptotics, $\operatorname{tr}(W_2)F_{\mathrm{eff}}$ converges in distribution to $\xi'\xi$ with $\xi\sim N(C,W_2)$, a weighted sum of independent noncentral $\chi^2_1$ variables with weights the eigenvalues of $W_2$. The Nagar approximation to the bias of 2SLS (and of LIML), normalized by the benchmark $\sqrt{\operatorname{tr}(W_1)/\operatorname{tr}(W_2)}$, is bounded above by a function of $\mu_{\mathrm{eff}}^2=C'C/\operatorname{tr}(W_2)$ and of the eigenvalues of $W_1,W_2,W_{12}$ that decreases in $\mu_{\mathrm{eff}}^2$. Consequently, rejecting the null that this normalized bias exceeds a threshold $\tau$ when $F_{\mathrm{eff}}$ exceeds a critical value computed from the weighted noncentral chi-square bound has asymptotic size at most the nominal level.

## Expansion

- Derive the weak-instrument limits of $F_{\mathrm{eff}}$ and of the 2SLS and LIML estimators as functions of Gaussian vectors.
- Apply a Nagar-type expansion to the limiting estimators to approximate their bias in terms of $C$ and the covariance blocks.
- Bound the normalized Nagar bias over the endogeneity structure by a decreasing function of $\mu_{\mathrm{eff}}^2$.
- Invert the bound using the weighted noncentral chi-square law to obtain conservative critical values.

## Depends on

- [Nagar small-disturbance bias expansion of k-class estimators](nagar-k-class-bias-expansion.md)

## Proof depends on

- [Nagar small-disturbance bias expansion of k-class estimators](nagar-k-class-bias-expansion.md)

## Sources

- J. L. Montiel Olea, C. Pflueger (2013). [A Robust Test for Weak Instruments](https://doi.org/10.1080/00401706.2013.806694). *Journal of Business & Economic Statistics* 31, 358-369.
