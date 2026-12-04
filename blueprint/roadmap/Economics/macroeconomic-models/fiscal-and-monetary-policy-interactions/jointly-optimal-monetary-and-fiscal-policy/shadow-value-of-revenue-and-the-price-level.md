# Shadow value of revenue and the price level under optimal policy

In the [linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md), let

$$(\pi_t, y_t, \hat\tau_t, \hat b_t, \varphi_{1t}, \varphi_{2t})_{t\ge t_0}$$

satisfy its first-order conditions, and write
$c = q_\pi^{-1}[1 + (1-\beta)b_\tau/(\kappa\psi)]$. Then:

1. $\varphi_{2t} = \mathbb{E}_t\varphi_{2,t+1}$ for every $t \ge t_0$: the shadow value of government revenue is a martingale;
2. $\pi_t = c\,(\varphi_{2t} - \varphi_{2,t-1})$ for every $t > t_0$;
3. the log price level $p_t$ satisfies $p_t - c\,\varphi_{2t} = p_{t_0} - c\,\varphi_{2,t_0}$ for every $t \ge t_0$, and $\mathbb{E}_tp_{t+1} = p_t$ for every
   $t \ge t_0$: from date $t_0$ on, the price level is a martingale.

Part 1 is the first-order condition for $\hat b_t$. For part 2, the condition for $\hat\tau_s$ gives $\varphi_{1s} = (1-\beta)b_\tau\psi^{-1}\varphi_{2s}$ for
every $s \ge t_0$; for $t > t_0$ it applies at both $t$ and $t - 1$, and substituting into the condition for $\pi_t$ gives the formula. At $t = t_0$ the
condition for $\pi_{t_0}$ involves the multipliers $\varphi_{1,t_0-1}, \varphi_{2,t_0-1}$ of the initial commitments, which need not satisfy that relation,
so part 2 is not claimed there. Part 3: summing part 2 over $t_0 < s \le t$ gives the first identity, and for $t \ge t_0$,

$$\mathbb{E}_tp_{t+1} - p_t = \mathbb{E}_t\pi_{t+1} = c\,(\mathbb{E}_t\varphi_{2,t+1} - \varphi_{2t}) = 0$$

by parts 1 and 2.

## Depends on

- [Linear-quadratic problem of jointly optimal policy](linear-quadratic-problem-of-jointly-optimal-policy.md)

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 4: the first-order conditions (34)–(37), the inflation dynamics (38) and the discussion of the unit root in the price level (printed pp.293–295).
