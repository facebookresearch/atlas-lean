# Conditional Granger causality of differenced series in the time domain

**Setting.** Let $X_t, Y_t, Z_t$ be time series with values in $\mathbb{R}^{\iota_X}$, $\mathbb{R}^{\iota_Y}$, $\mathbb{R}^{\iota_Z}$ for finite coordinate sets, $\iota_X$ nonempty, on a probability space, for example expression levels of genes. Let $\Delta^k$ denote the $k$-th difference operator, $\Delta = 1 - L$ with lag operator $L$, and assume that every coordinate of $\Delta^k X_s$, $\Delta^k Y_s$ and $\Delta^k Z_s$ is square integrable at every time $s$. Fix $p$ and a time $t$, and fit by population least squares, with intercepts and the same $p$ past lags:

- the $X$ equation of the joint model of $(\Delta^k X, \Delta^k Z)$ on their pasts, with linear predictor $P_1$ and prediction error $\varepsilon_{1t} = \Delta^k X_t - P_1$;
- the $X$ equation of the joint model of $(\Delta^k X, \Delta^k Y, \Delta^k Z)$ on their pasts, with linear predictor $P_3$ and prediction error $\varepsilon_{3t} = \Delta^k X_t - P_3$.

**Definition.** The [conditional Granger causality](conditional-granger.md) from $Y$ to $X$ given $Z$ is

$$F_{Y \to X \mid Z} = \ln \frac{\det \Sigma_1}{\det \Sigma_3},$$

where $\Sigma_1$ and $\Sigma_3$ are the covariance matrices of the prediction errors $\varepsilon_{1t}$ and $\varepsilon_{3t}$.

**Property.** Both least-squares fits exist. For any such fits with $\Sigma_3$ positive definite, $\Sigma_1 - \Sigma_3$ is positive semidefinite and $F_{Y\to X\mid Z} \ge 0$; $F_{Y\to X\mid Z} = 0$ if and only if adding the past of $Y$ leaves the optimal prediction of every $X$ coordinate unchanged almost surely, $P_1 = P_3$; in particular $F_{Y\to X\mid Z} = 0$ when all coefficients of past $Y$ in the full $X$ equation vanish. For a single $X$ coordinate, $F_{Y\to X\mid Z}$ is the logarithm of the ratio of the residual variances.

## Sources

- C. Zou, C. Ladroue, S. Guo, J. Feng, "Identifying interactions in the time and frequency domains in local and global networks - A Granger Causality Approach", BMC Bioinformatics (2010), Methods: conditional Granger causality in the time domain (Eqs. (1)–(6)), <https://doi.org/10.1186/1471-2105-11-337>, PMCID PMC2897832.
