# Merton intertemporal CAPM

When investment opportunities move with state variables, equilibrium expected excess returns in a continuous-time economy are linear in the market beta and in betas against portfolios hedging each state variable, extending the CAPM by intertemporal hedging demands.

**Setting.** There are $n$ risky assets with $dP_i/P_i=\alpha_i\,dt+\sigma_i^\top dW$ and an instantaneous riskless rate $r$, all coefficients functions of an $m$-dimensional diffusion state vector $s$; the instantaneous covariance matrix $\Omega$ of returns is positive definite. Investors with homogeneous beliefs maximize time-additive expected utility of consumption, with indirect utilities $J^k(W,s,t)$ satisfying $J^k_W>0$ and $J^k_{WW}<0$. Markets clear, $M$ denotes the market portfolio, and $H_1,\dots,H_m$ are portfolios whose returns have maximal instantaneous correlation with $ds_1,\dots,ds_m$; assume the returns of $M,H_1,\dots,H_m$ have nonsingular instantaneous covariance matrix.

**Theorem (Merton 1973).** Let $(\beta_{iM},\beta_{i1},\dots,\beta_{im})$ be the coefficients of the instantaneous multiple regression of $dP_i/P_i$ on the returns of $M,H_1,\dots,H_m$. Then for every asset $i$,

$$
\alpha_i-r=\beta_{iM}(\alpha_M-r)+\sum_{j=1}^m\beta_{ij}(\alpha_{H_j}-r).
$$

If $r$ and the opportunity set are constant, there is no hedging demand and $\alpha_i-r=\beta_i(\alpha_M-r)$ with the simple market beta $\beta_i$, the CAPM, with the fully invested risky market portfolio on the [mean-variance frontier](mean-variance-frontier-portfolio.md) of the risky assets for the instantaneous means $\alpha$ and covariance matrix $\Omega$. The hedge coefficients of the multiple regression need not vanish then: for the asset $i=H_1$ the coefficient on $H_1$ is $1$.

## Expansion

- Each investor's first-order condition gives risky weights $T^k\Omega^{-1}(\alpha-r\mathbf{1})/W^k+\sum_j h^k_j\Omega^{-1}\omega_{s_j}/W^k$, with $T^k=-J^k_W/J^k_{WW}$, $h^k_j=-J^k_{Ws_j}/J^k_{WW}$ and $\omega_{s_j}$ the covariance vector of returns with $ds_j$.
- Aggregating with market clearing expresses $\alpha-r\mathbf{1}$ as a linear combination of $\Omega w_M$ and the vectors $\omega_{s_j}$.
- Replace each $\omega_{s_j}$ by the covariance with the hedge portfolio $H_j$ and apply the multiple-regression identity to obtain the beta form.

## Depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Proof depends on

- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Merton, An intertemporal capital asset pricing model (1973)](https://doi.org/10.2307/1913811)
