# Bekker many-instrument asymptotics: 2SLS inconsistent, LIML consistent

When the number of instruments grows proportionally with the sample size, two-stage least squares converges to a biased limit whenever the regressors are endogenous, whereas limited-information maximum likelihood stays consistent and asymptotically normal with a variance larger than the textbook formula.

**Setting.** Take a Bekker sequence: $y=Y\beta+u$, $Y=Z\Pi+V$ with $Y\in\mathbb R^{n\times g}$, $Z\in\mathbb R^{n\times L_n}$ nonstochastic of full column rank, $L_n/n\to\alpha\in[0,1)$, exogenous covariates partialled out, rows $(u_i,V_i')$ i.i.d. with mean zero, finite fourth moments and positive definite covariance with blocks $\sigma_{uu}$, $\sigma_{Vu}\in\mathbb R^g$ and $\Sigma_{VV}$, and $\Pi'Z'Z\Pi/n\to\Phi$ positive definite.

**Theorem (Bekker 1994).**

- Two-stage least squares, which is inconsistent when $\alpha>0$ and $\sigma_{Vu}\ne0$, satisfies

    $$
    \hat\beta_{\mathrm{2SLS}}\xrightarrow{p}\beta+\alpha(\Phi+\alpha\Sigma_{VV})^{-1}\sigma_{Vu},
    $$

- LIML is consistent, and with Gaussian errors

    $$
    \sqrt n(\hat\beta_{\mathrm{LIML}}-\beta)\xrightarrow{d}N\Bigl(0,\ \sigma_{uu}\Phi^{-1}+\frac{\alpha}{1-\alpha}\Phi^{-1}\bigl(\sigma_{uu}\Sigma_{VV}-\sigma_{Vu}\sigma_{Vu}'\bigr)\Phi^{-1}\Bigr).
    $$

- Replacing $\Phi$, $\sigma_{uu}$, $\sigma_{Vu}$, $\Sigma_{VV}$ and $\alpha$ by sample analogues gives a consistent estimator of this variance, whereas the conventional formula $\sigma_{uu}\Phi^{-1}$ understates it when $\alpha>0$.

## Expansion

- Show $Y'P_ZY/n\to\Phi+\alpha\Sigma_{VV}$ and $Y'P_Zu/n\to\alpha\sigma_{Vu}$ using traces of the projection, giving the 2SLS limit.
- Show the LIML eigenvalue satisfies $\hat\kappa-1\xrightarrow{p}\alpha/(1-\alpha)$ after rescaling, so the k-class correction cancels the many-instrument bias.
- Linearize LIML and apply a central limit theorem to quadratic forms in the errors with weights $P_Z-\tfrac{\alpha}{1-\alpha}M_Z$.
- Compute the variance of these quadratic forms under Gaussianity to obtain the extra term.

## Depends on

- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)
- [Many-instrument and many-weak-instrument asymptotic sequences](many-instrument-asymptotic-sequence.md)

## Proof depends on

None.

## Sources

- P. A. Bekker (1994). [Alternative Approximations to the Distributions of Instrumental Variable Estimators](https://doi.org/10.2307/2951662). *Econometrica* 62, 657.
