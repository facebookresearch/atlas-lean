# Optimal target criteria for monetary and fiscal policy

In the [linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md), let

$$m_\varphi = -q_y^{-1}\psi^{-1}(1-\beta)b_\tau + q_y^{-1}\bigl[(1-\beta)b_y + \sigma^{-1}\bigr],\qquad n_\varphi = -q_y^{-1}\sigma^{-1},\qquad \omega_\varphi = -q_\pi^{-1}\bigl(\kappa^{-1}(1-\beta)b_\tau\psi^{-1} + 1\bigr),$$

The page assumes $m_\varphi \ne 0$ and $\omega_\varphi \ne 0$. Let

$$(\pi_t, y_t, \hat\tau_t, \hat b_t, \varphi_{1t}, \varphi_{2t})_{t\ge t_0}$$

satisfy the first-order conditions of that problem. Then:

1. *Flexible inflation target.* For every $t \ge t_0 + 2$,

    $$\pi_t + \frac{n_\varphi}{m_\varphi}\pi_{t-1} + \frac{\omega_\varphi}{m_\varphi}(y_t - y_{t-1}) = 0 .$$

2. *Price-level target for fiscal policy.* For every $t \ge t_0$, $\mathbb{E}_t\pi_{t+1} = 0$.

The coefficients depend only on the structural parameters and the loss weights, not on the disturbance processes $\hat\tau^*_t$ and $f_t$. The level of the
output gap does not enter the first criterion, only its change.

The source states these as its target criteria (41) and (42), with the coefficients defined in its appendix (Section 7.10), and assigns the first to
the central bank and the second to the fiscal authority. The following are not stated here:

- its claim that a commitment to both criteria determines a unique nonexplosive equilibrium that is optimal from a timeless perspective (its Appendix 7.11);
- its fiscal decision rule;
- its representation (47) of inflation through present values.

## Depends on

- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)
- [Shadow value of revenue and the price level under optimal policy](shadow-value-of-revenue-and-the-price-level.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 5, equations (41)–(42) (printed pp.301–302), and Section 7.10 (printed pp.329–330).
