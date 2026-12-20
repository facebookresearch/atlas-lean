# Chao-Swanson consistency with many weak instruments

When instruments are numerous and individually weak, LIML and Fuller remain consistent as long as the concentration parameter grows faster than the square root of the number of instruments, while two-stage least squares needs it to grow faster than the number of instruments itself.

**Setting.** Take a many-weak-instrument sequence with one endogenous regressor: $y=Y\beta+u$, $Y=Z\Pi_n+V$, $Z\in\mathbb R^{n\times L_n}$ nonstochastic of full column rank, $L_n\to\infty$, $L_n/n\to\alpha\in[0,1)$, $\mu_n^2\to\infty$, rows $(u_i,V_i)$ i.i.d. with mean zero, finite fourth moments and positive definite covariance with entries $\sigma_{uu},\sigma_{uV},\sigma_{VV}$.

**Theorem (Chao and Swanson 2005).**

- If $\sigma_{uV}\ne0$, two-stage least squares is consistent if and only if $L_n/\mu_n^2\to0$; if $L_n/\mu_n^2\to\tau\in(0,\infty)$ and $\alpha=0$, then

    $$
    \hat\beta_{\mathrm{2SLS}}\xrightarrow{p}\beta+\frac{\tau}{1+\tau}\,\frac{\sigma_{uV}}{\sigma_{VV}} .
    $$

- LIML and Fuller are consistent whenever $\sqrt{L_n}/\mu_n^2\to0$, including cases where $L_n/\mu_n^2\to\infty$.
- When $L_n/\mu_n^2\to\infty$, the two-stage least-squares probability limit is $\beta+\sigma_{uV}/\sigma_{VV}$. The stated sufficient condition for LIML and Fuller does not assert deterministic probability limits when $\mu_n^2/\sqrt{L_n}$ stays bounded.

## Expansion

- Decompose $Y'P_ZY$ and $Y'P_Zu$ into signal, cross and noise terms of orders $\mu_n^2$, $\mu_n$ and $L_n$.
- Use laws of large numbers for quadratic forms $V'P_ZV/L_n$ and $V'P_Zu/L_n$ to derive the 2SLS limit.
- For LIML, show that the eigenvalue correction removes the $L_n$-order noise, leaving fluctuations of order $\sqrt{L_n}$ relative to $\mu_n^2$.
- Derive the pseudo-true limits when the rate conditions fail.

## Depends on

- [Many-instrument and many-weak-instrument asymptotic sequences](many-instrument-asymptotic-sequence.md)

## Proof depends on

- [Bekker many-instrument asymptotics: 2SLS inconsistent, LIML consistent](bekker-many-instrument-asymptotics.md)

## Sources

- J. C. Chao, N. R. Swanson (2005). [Consistent Estimation with a Large Number of Weak Instruments](https://doi.org/10.1111/j.1468-0262.2005.00632.x). *Econometrica* 73, 1673-1692.
