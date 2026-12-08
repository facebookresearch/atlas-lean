# Linear-quadratic problem of jointly optimal policy

The *linear-quadratic problem of jointly optimal policy* chooses processes $\{\pi_t, y_t, \hat\tau_t, \hat b_t\}_{t\ge t_0}$ (inflation, the
welfare-relevant output gap, the tax rate and real public debt, in deviations from steady state) to minimize

$$\mathbb{E}_{t_0}\sum_{t\ge t_0}\beta^{t-t_0}\Bigl[\tfrac12 q_y y_t^2 + \tfrac12 q_\pi\pi_t^2\Bigr],\qquad q_y, q_\pi > 0,$$

subject, for every $t \ge t_0$, to the aggregate-supply relation

$$\pi_t = \kappa[y_t + \psi(\hat\tau_t - \hat\tau^*_t)] + \beta\mathbb{E}_t\pi_{t+1}$$

the flow
solvency condition

$$\hat b_{t-1} - \pi_t - \sigma^{-1}y_t + f_t = (1-\beta)\bigl[b_yy_t + b_\tau(\hat\tau_t - \hat\tau^*_t)\bigr] + \beta\,\mathbb{E}_t\bigl[\hat b_t - \pi_{t+1} - \sigma^{-1}y_{t+1} + f_{t+1}\bigr],$$

together with a transversality condition; the page assumes bounded paths, for which the flow condition in every period is equivalent to the source's intertemporal solvency condition (25) in every period (source, footnote 20),

with $\kappa, \psi, \sigma > 0$, coefficients $b_y, b_\tau$, exogenous $\hat\tau^*_t$ (the tax change offsetting cost-push shocks) and $f_t$ (composite fiscal
stress), given $\hat b_{t_0-1}$ and initial commitments $\pi_{t_0} = \bar\pi_{t_0}$, $y_{t_0} = \bar y_{t_0}$. Its *Lagrangian*, with multipliers $\varphi_{1t}$ on the aggregate-supply
relation, $\varphi_{2t}$ on solvency and $\varphi_{1,t_0-1}, \varphi_{2,t_0-1}$ attached to the initial commitments, is

$$\begin{aligned}L = \mathbb{E}_{t_0}\sum_{t\ge t_0}\beta^{t-t_0}\Bigl\{&\tfrac12 q_yy_t^2 + \tfrac12 q_\pi\pi_t^2 + \varphi_{1t}\bigl[-\kappa^{-1}\pi_t + y_t + \psi(\hat\tau_t - \hat\tau^*_t) + \kappa^{-1}\beta\pi_{t+1}\bigr]\\
&+ \varphi_{2t}\bigl[\hat b_{t-1} - \pi_t - \sigma^{-1}y_t + f_t - (1-\beta)\bigl(b_yy_t + b_\tau(\hat\tau_t - \hat\tau^*_t)\bigr) - \beta\bigl(\hat b_t - \pi_{t+1} - \sigma^{-1}y_{t+1} + f_{t+1}\bigr)\bigr]\Bigr\}\\
&+ \bigl(\kappa^{-1}\varphi_{1,t_0-1} + \varphi_{2,t_0-1}\bigr)\pi_{t_0} + \sigma^{-1}\varphi_{2,t_0-1}y_{t_0}.\end{aligned}$$

Its *first-order conditions* are the stationarity conditions

$$\partial L/\partial\pi_t = \partial L/\partial y_t = \partial L/\partial\hat\tau_t = \partial L/\partial\hat b_t = 0$$

for
$t \ge t_0$, taken conditionally on date-$t$ information. Each of $\pi_t$, $y_t$ and $\hat b_t$ appears in the terms of dates $t$ and $t - 1$ (for $t = t_0$, in the
initial-commitment terms), and collecting coefficients gives, for $t \ge t_0$,

$$q_\pi\pi_t = \kappa^{-1}(\varphi_{1t} - \varphi_{1,t-1}) + (\varphi_{2t} - \varphi_{2,t-1}),\qquad q_yy_t = -\varphi_{1t} + [(1-\beta)b_y + \sigma^{-1}]\varphi_{2t} - \sigma^{-1}\varphi_{2,t-1},$$

$$\psi\varphi_{1t} = (1-\beta)b_\tau\varphi_{2t},\qquad \varphi_{2t} = \mathbb{E}_t\varphi_{2,t+1}.$$

This page defines this system; it makes no claim that a solution is an optimal plan.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Benigno and M. Woodford, "Optimal monetary and fiscal policy: a linear-quadratic approach", *NBER Macroeconomics Annual* 18:271–333, published 2004 (volume dated 2003), <https://doi.org/10.1086/ma.18.3585260>, Section 2: loss (20), aggregate supply (23), solvency (25)–(26); Section 4: the Lagrangian and conditions (34)–(37).
