# Optimal policy with indexed debt and flexible prices

In the flexible-price problem of [optimal policy with flexible prices](optimal-policy-with-flexible-prices.md), suppose instead that public debt is riskless and indexed, so that $\underline b_{t-1} = \hat b_{t-1} - \pi_t$, the
real value of private claims on the government at the start of date $t$, is predetermined. The objective and constraints then involve $y_t$, $\hat\tau_t$ and $\underline b_t$
but not $\pi_t$, so the path of inflation does not affect welfare. With multipliers $\varphi_{1t}$ on the aggregate-supply relation and $\varphi_{2t}$ on solvency, the first-order conditions are

$$q_yy_t = -\varphi_{1t} + [(1 - \beta)b_y + \sigma^{-1}]\varphi_{2t} - \sigma^{-1}\varphi_{2,t-1},\qquad \psi\varphi_{1t} = (1 - \beta)b_\tau\varphi_{2t},\qquad \varphi_{2t} = \mathbb{E}_t\varphi_{2,t+1},$$

for $t \ge t_0$, with $\varphi_{2,t_0-1}$ the multiplier of an initial commitment on $y_{t_0}$. Let processes $y_t$, $\hat\tau_t$, $\underline b_t$, $\varphi_{1t}$ and $\varphi_{2t}$, for $t \ge t_0$, satisfy them together with the aggregate-supply relation, and put

$$m_\varphi = q_y^{-1}\bigl[(1 - \beta)b_y + \sigma^{-1} - (1 - \beta)b_\tau\psi^{-1}\bigr],\qquad n_\varphi = -q_y^{-1}\sigma^{-1}.$$

1. $\varphi_{2t}$ is a martingale.
2. $y_t = m_\varphi\varphi_{2t} + n_\varphi\varphi_{2,t-1}$ for every $t \ge t_0$.
3. $\hat\tau_t = \hat\tau^*_t - \psi^{-1}y_t$ for every $t \ge t_0$.

Put $D = b_y - b_\tau\psi^{-1}$,

$$m_b = n_\varphi\bigl[\sigma^{-1} + (1 - \beta)D\bigr],\qquad n_b = -(m_\varphi + n_\varphi)(\sigma^{-1} + D),$$

and suppose $m_b + n_b \ne 0$ and that the processes are bounded. Then, for every $t \ge t_0$:

4. the multiplier follows

    $$\varphi_{2t} = \frac{m_b}{m_b + n_b}\varphi_{2,t-1} - \frac{f_t + \underline b_{t-1}}{m_b + n_b};$$

5. the debt follows $\underline b_t = -\mathbb{E}_tf_{t+1} - n_b\varphi_{2t}$.

The source's description of $\varphi_{2t}$, $y_t$ and $\hat\tau_t$ as unit-root processes, and its discussion of tax smoothing, are not stated here.

## Depends on

- [Optimal policy with flexible prices](optimal-policy-with-flexible-prices.md)
- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 3, the indexed-debt case, Lagrangian (30) and first-order conditions (31)–(33), and the solution on p.292 (pp.290–292), and Section 7.10, the coefficients $m_\varphi$, $n_\varphi$ and $m_b$ (pp.329–330).
