# Panel data models with interactive fixed effects

For $i = 1, \dots, N$ and $t = 1, \dots, T$, the outcome follows

$$
Y_{it} = X_{it}'\beta + \lambda_i' F_t + \varepsilon_{it},
$$

with $p \times 1$ regressors $X_{it}$, $r \times 1$ unobserved factors $F_t$ and loadings $\lambda_i$, and errors $\varepsilon_{it}$. The *interactive effect* $\lambda_i'F_t$ contains the additive effects $\alpha_i + \xi_t$ as the special case $F_t = (1, \xi_t)'$, $\lambda_i = (\alpha_i, 1)'$. Stacking over $t$, $Y_i = X_i\beta + F\lambda_i + \varepsilon_i$ with $X_i$ of size $T \times p$, $F = (F_1, \dots, F_T)'$ and $\Lambda = (\lambda_1, \dots, \lambda_N)'$.

*Normalizations.* $F'F/T = I_r$ (6) and $\Lambda'\Lambda$ diagonal (7). For $F$ with $F'F/T = I_r$, $M_F = I_T - FF'/T$ is the orthogonal projection onto the orthogonal complement of the columns of $F$.

*Least squares.* The estimator minimizes

$$
\mathrm{SSR}(\beta, F, \Lambda) = \sum_{i=1}^N (Y_i - X_i\beta - F\lambda_i)'(Y_i - X_i\beta - F\lambda_i)
$$

subject to (6) and (7).

*Identification matrix.* With $a_{ik} = \lambda_i'(\Lambda'\Lambda/N)^{-1}\lambda_k$, let

$$
D(F) = \frac{1}{NT}\sum_{i=1}^N X_i'M_FX_i - \frac1T\Bigl[\frac{1}{N^2}\sum_{i=1}^N\sum_{k=1}^N X_i'M_FX_k\, a_{ik}\Bigr].
$$

*Assumptions* (a constant $M < \infty$ is fixed):

- **A** $E\|X_{it}\|^4 \le M$, and $\inf\{D(F) : F'F/T = I_r\} > 0$ (positive definite).
- **B** $E\|F_t\|^4 \le M$ with $T^{-1}\sum_t F_tF_t' \to \Sigma_F > 0$ in probability; $E\|\lambda_i\|^4 \le M$ with $\Lambda'\Lambda/N \to \Sigma_\Lambda > 0$ in probability.
- **C** Weak serial and cross-sectional dependence and heteroskedasticity:
  - $E\varepsilon_{it} = 0$ and $E|\varepsilon_{it}|^8 \le M$;
  - for all $i, j, t, s$,

    $$
    |E\varepsilon_{it}\varepsilon_{js}| \le \min\{\bar\sigma_{ij}, \tau_{ts}\},
    $$

    where $N^{-1}\sum_{i,j}\bar\sigma_{ij}$, $T^{-1}\sum_{t,s}\tau_{ts}$ and $(NT)^{-1}\sum_{i,j,t,s}|E\varepsilon_{it}\varepsilon_{js}|$ are at most $M$;

  - the largest eigenvalue of $E\varepsilon_i\varepsilon_i'$ is bounded uniformly;
  - for every $(t, s)$, $E\bigl|N^{-1/2}\sum_{i=1}^N [\varepsilon_{is}\varepsilon_{it} - E(\varepsilon_{is}\varepsilon_{it})]\bigr|^4 \le M$;
  - $T^{-2}N^{-1}\sum_{t,s,u,v}\sum_{i,j}|\operatorname{cov}(\varepsilon_{it}\varepsilon_{is}, \varepsilon_{ju}\varepsilon_{jv})| \le M$ and $T^{-1}N^{-2}\sum_{t,s}\sum_{i,j,k,\ell}|\operatorname{cov}(\varepsilon_{it}\varepsilon_{jt}, \varepsilon_{ks}\varepsilon_{\ell s})| \le M$.
- **D** $\varepsilon_{it}$ is independent of $X_{js}$, $\lambda_j$ and $F_s$ for all $i, t, j, s$.

## Depends on

None.

## Proof depends on

None: this page defines objects.

## Sources

- J. Bai, "Panel data models with interactive fixed effects", *Econometrica* 77(4):1229–1279, 2009, <https://doi.org/10.3982/ECTA6135>: Section 1 (model (1)), Section 3 (equations (5)–(8)) and Section 4 ($D(F)$ and Assumptions A–D).
