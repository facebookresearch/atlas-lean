# Optimal target criteria for monetary and fiscal policy

In the [linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md), let

$$m_\varphi = -q_y^{-1}\psi^{-1}(1-\beta)b_\tau + q_y^{-1}\bigl[(1-\beta)b_y + \sigma^{-1}\bigr],\qquad n_\varphi = -q_y^{-1}\sigma^{-1},\qquad \omega_\varphi = -q_\pi^{-1}\bigl(\kappa^{-1}(1-\beta)b_\tau\psi^{-1} + 1\bigr),$$

and assume $m_\varphi \ne 0$ and $\omega_\varphi \ne 0$. Let

$$(\pi_t, y_t, \hat\tau_t, \hat b_t, \varphi_{1t}, \varphi_{2t})_{t\ge t_0}$$

satisfy the first-order conditions of that problem. Then:

1. *Flexible inflation target.* For every $t \ge t_0 + 2$,

    $$\pi_t + \frac{n_\varphi}{m_\varphi}\pi_{t-1} + \frac{\omega_\varphi}{m_\varphi}(y_t - y_{t-1}) = 0 .$$

2. *Price-level target for fiscal policy.* For every $t \ge t_0$, $\mathbb{E}_t\pi_{t+1} = 0$.

The coefficients depend only on the structural parameters and the loss weights, not on the disturbance processes $\hat\tau^*_t$ and $f_t$. The level of the
output gap does not enter the first criterion, only its change.

*Proof.* Write $a = (1-\beta)b_\tau/\psi$, $C = 1 + a/\kappa$ and $B = (1-\beta)b_y + \sigma^{-1} - a$, so that $m_\varphi = B/q_y$, $n_\varphi = -\sigma^{-1}/q_y$ and $\omega_\varphi = -C/q_\pi$; in particular $B \ne 0$ and $C \ne 0$. The condition for $\hat\tau_t$ gives $\varphi_{1t} = a\varphi_{2t}$ for $t \ge t_0$. Substituting into the conditions for $\pi_t$ and $y_t$:

- for $t > t_0$, $q_\pi\pi_t = C(\varphi_{2t} - \varphi_{2,t-1})$;
- for $t > t_0$, $q_yy_t = B\varphi_{2t} - \sigma^{-1}\varphi_{2,t-1}$.

For $t \ge t_0 + 2$, subtract the second relation at $t - 1$ from that at $t$:

$$q_y(y_t - y_{t-1}) = B(\varphi_{2t} - \varphi_{2,t-1}) - \sigma^{-1}(\varphi_{2,t-1} - \varphi_{2,t-2}).$$

Replace each change of $\varphi_2$ by $q_\pi\pi/C$ at the same date, and divide by $Bq_\pi/C$. Since $n_\varphi/m_\varphi = -1/(\sigma B)$ and $\omega_\varphi/m_\varphi = -Cq_y/(Bq_\pi)$, this gives part 1; the identity was checked symbolically. Part 2 is part 3
of [shadow value of revenue and the price level](shadow-value-of-revenue-and-the-price-level.md). $\square$

The source states these as its target criteria (41) and (42), with the coefficients defined in its appendix (Section 7.10), and assigns the first to
the central bank and the second to the fiscal authority. The following are not stated here:

- its claim that a commitment to both criteria determines a unique nonexplosive equilibrium that is optimal from a timeless perspective (its Appendix 7.11);
- its fiscal decision rule;
- its representation (47) of inflation through present values.

The proof is this page's own.

## Depends on

- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)
- [Shadow value of revenue and the price level under optimal policy](shadow-value-of-revenue-and-the-price-level.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 5, equations (41)–(42) (printed pp.301–302), and Section 7.10 (printed pp.329–330).
