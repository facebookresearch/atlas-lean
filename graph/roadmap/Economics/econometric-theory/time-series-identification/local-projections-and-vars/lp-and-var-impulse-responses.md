# Local projection and recursive VAR impulse responses

Let the real square-integrable
series $w_t = (r_t', x_t, y_t, q_t')'$ on a probability space have integer dates, scalar $x,y$
and possibly empty control blocks. Use orthogonal projections onto closed linear spans in
$L^2$ with an intercept. Assume covariance stationarity, pure nondeterminism, nonsingular
spectral density at every frequency and absolutely summable Wold coefficients. Assume the
projection on the strict past is $c + \sum_{k ≥ 1} A_k w_{t-k}$ in $L^2$, the lag polynomial
$I - \sum_{k ≥ 1} A_k L^k$ has an absolutely summable inverse $\sum_{h ≥ 0} C_h L^h$, and
the forecast error $u_t$ has positive definite covariance $Σ_u$. Also assume a positive second
moment for the residual of $x_t$ on the past and $r_t$. No joint Gaussianity is required.

Construct the following two sequences for all horizons $h ≥ 0$:

* At every $t$, project $y_{t+h}$ on the past, $r_t$ and $x_t$. The LP response $β_h$ is the
  unique scalar for which the fitted value minus $β_h x_t$ belongs to the closed span of
  the intercept, the past and $r_t$. The fit is $a_h + β_h x_t + γ_h' r_t +
  \sum_{k ≥ 1} δ_{h,k}' w_{t-k}$, with convergence in lag order in $L^2$.
* For $Σ_u = BB'$ with $B$ lower triangular with positive diagonal, the recursive shocks are
  $η_t = B^{-1}u_t$. The VAR response $θ_h$ is entry $(y,x)$ of $C_h B$.

## Sources

- [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and footnotes 9 and 11)](<https://doi.org/10.3982/ECTA17813>) (not read; unverified).
