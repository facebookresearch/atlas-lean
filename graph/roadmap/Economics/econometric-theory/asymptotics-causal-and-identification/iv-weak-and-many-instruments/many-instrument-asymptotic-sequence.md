# Many-instrument and many-weak-instrument asymptotic sequences

Many-instrument asymptotics embed a linear instrumental-variables model in a sequence where the number of instruments grows with the sample size, possibly with weak first stages, to approximate finite-sample behavior when instruments are numerous relative to their strength.

**Setting.** For each $n$ consider $y_n=Y_n\beta+u_n$ and $Y_n=Z_n\Pi_n+V_n$ with one endogenous regressor, $Z_n\in\mathbb R^{n\times L_n}$ nonstochastic of full column rank $L_n<n$ (exogenous covariates partialled out), and rows $(u_i,V_i)$ i.i.d. with mean zero and positive definite covariance with entries $\sigma_{uu},\sigma_{uV},\sigma_{VV}$.

**Definition (Concentration parameter).**

$$
\mu_n^2=\frac{\Pi_n'Z_n'Z_n\Pi_n}{\sigma_{VV}} .
$$

**Definition (Asymptotic sequences).**

- Bekker (proportional) sequence: $L_n/n\to\alpha\in[0,1)$ and $\mu_n^2/n\to\mu_\infty^2\in(0,\infty)$.
- Many weak instruments: $L_n\to\infty$ and $\mu_n^2\to\infty$, possibly with $\mu_n^2/n\to0$; behavior is governed by the limits of $L_n/\mu_n^2$ and $\sqrt{L_n}/\mu_n^2$.
- Weak instruments (Staiger–Stock): $L_n=L$ fixed, $Z_n'Z_n/n\to Q_{ZZ}$ positive definite, and $\Pi_n=C/\sqrt n$ for a fixed vector $C$, so $\mu_n^2\to C'Q_{ZZ}C/\sigma_{VV}$.

**Conventions.** With $g>1$ endogenous regressors, $\mu_n^2$ is replaced by the smallest eigenvalue of the concentration matrix $\Sigma_{VV}^{-1/2}\Pi_n'Z_n'Z_n\Pi_n\Sigma_{VV}^{-1/2}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. A. Bekker (1994). [Alternative Approximations to the Distributions of Instrumental Variable Estimators](https://doi.org/10.2307/2951662). *Econometrica* 62, 657.
- J. C. Chao, N. R. Swanson (2005). [Consistent Estimation with a Large Number of Weak Instruments](https://doi.org/10.1111/j.1468-0262.2005.00632.x). *Econometrica* 73, 1673-1692.
