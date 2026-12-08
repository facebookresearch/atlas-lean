# Shadow value of revenue and the price level under optimal policy

In the [linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md), let

$$(\pi_t, y_t, \hat\tau_t, \hat b_t, \varphi_{1t}, \varphi_{2t})_{t\ge t_0}$$

satisfy its first-order conditions, and write
$c = q_\pi^{-1}[1 + (1-\beta)b_\tau/(\kappa\psi)]$. Then:

1. $\varphi_{2t} = \mathbb{E}_t\varphi_{2,t+1}$ for every $t \ge t_0$: the shadow value of government revenue is a martingale;
2. $\pi_t = c\,(\varphi_{2t} - \varphi_{2,t-1})$ for every $t > t_0$;
3. the log price level $p_t$ satisfies $p_t - c\,\varphi_{2t} = p_{t_0} - c\,\varphi_{2,t_0}$ for every $t \ge t_0$, and $\mathbb{E}_tp_{t+1} = p_t$ for every
   $t \ge t_0$: from date $t_0$ on, the price level is a martingale.

## Depends on

- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 4: the first-order conditions (34)–(37), the inflation dynamics (38) and the discussion of the unit root in the price level (printed pp.293–295).
