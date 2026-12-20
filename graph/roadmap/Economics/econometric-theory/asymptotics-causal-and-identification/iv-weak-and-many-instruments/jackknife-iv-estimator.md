# Jackknife instrumental variables removes many-instrument bias

Replacing each first-stage fitted value by its leave-one-out counterpart makes the constructed instrument independent of the observation's own structural error, so jackknife instrumental variables avoids the many-instrument bias of two-stage least squares.

**Setting.** Let $y=X\beta+\varepsilon$ with $X\in\mathbb R^{n\times p}$ (endogenous and exogenous regressors), instruments $Z\in\mathbb R^{n\times L}$ of full column rank, rows $(y_i,X_i,Z_i)$ independent, and $E[\varepsilon_i\mid Z]=0$. Let $\hat\Pi=(Z'Z)^{-1}Z'X$ and $h_i=Z_i'(Z'Z)^{-1}Z_i<1$. The leave-one-out fitted values are

$$
\hat X_i^{J}=\frac{\hat\Pi'Z_i-h_iX_i}{1-h_i}=\bigl(Z'X-Z_iX_i'\bigr)'\bigl(Z'Z-Z_iZ_i'\bigr)^{-1}Z_i ,
$$

and JIVE is $\hat\beta_{\mathrm{JIVE}}=(\hat X^{J\prime}X)^{-1}\hat X^{J\prime}y$.

**Theorem (Angrist, Imbens and Krueger 1999).** Each $\hat X_i^J$ is a function of $Z$ and $\{X_j\}_{j\ne i}$ only, so $E[\hat X_i^J\varepsilon_i\mid Z]=0$ whenever $E[X_j\varepsilon_i\mid Z]=0$ for $j\ne i$. Under a Bekker sequence with $L/n\to\alpha\in[0,1)$, $\Pi'Z'Z\Pi/n\to\Phi$ positive definite, $\max_ih_i\le\bar h<1$ and finite fourth moments, $\hat\beta_{\mathrm{JIVE}}\xrightarrow{p}\beta$, whereas two-stage least squares converges to a limit shifted by a term proportional to $\alpha$ times the endogeneity covariance. The leading many-instrument bias term of two-stage least squares, which grows with $L$, is absent from JIVE.

## Depends on

- [Many-instrument and many-weak-instrument asymptotic sequences](many-instrument-asymptotic-sequence.md)

## Proof depends on

None.

## Sources

- J. D. Angrist, G. W. Imbens, A. B. Krueger (1999). [Jackknife instrumental variables estimation](https://doi.org/10.1002/(sici)1099-1255(199901/02)14:1<57::aid-jae501>3.0.co;2-g). *Journal of Applied Econometrics* 14, 57-67.
