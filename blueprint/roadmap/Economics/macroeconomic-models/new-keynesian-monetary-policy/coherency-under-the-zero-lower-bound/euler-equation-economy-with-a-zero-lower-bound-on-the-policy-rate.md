# Euler-equation economy with a zero lower bound on the policy rate

Fix the steady-state gross real interest rate $r > 0$, the gross inflation target $\pi^* > 0$ and the Taylor-rule
coefficient $\psi > 0$. Let $(M_t)_{t \ge 0}$ be a positive exogenous process (the stochastic discount factor), $\Omega_t$ the
time-$t$ information set and $E_t(\cdot) = E(\cdot \mid \Omega_t)$. The gross nominal interest rate $R_t$ and gross inflation
$\pi_t > 0$ satisfy the consumption Euler equation and a Taylor rule bounded below by one (a zero net rate),

$$1 = E_t\!\left(M_{t+1}\,\frac{R_t}{\pi_{t+1}}\right), \qquad R_t = \max\left\{1,\; r\pi^*\left(\frac{\pi_t}{\pi^*}\right)^{\psi}\right\},$$

so that, substituting the rule,

$$1 = \max\left\{1,\; r\pi^*\left(\frac{\pi_t}{\pi^*}\right)^{\psi}\right\} E_t\!\left(\frac{M_{t+1}}{\pi_{t+1}}\right) \qquad (t \ge 0).$$

A *solution* is a sequence $(\pi_t)_{t \ge 0}$ of positive random variables, each $\pi_t$ a function of variables in $\Omega_t$,
that satisfies this equation for every $t \ge 0$ and every realization; it is *bounded* if $\sup_t \pi_t < \infty$, and the
analysis is restricted to bounded solutions. A solution is *fundamental* if each $\pi_t$ depends only on current and past
values of the exogenous process. The model is *coherent* if a bounded solution exists and *complete* if, in addition, it is
unique.

When $M_t = r^{-1}$ for every $t$, the exogenous process carries no information, so a fundamental solution is a deterministic
sequence and the equation reads $\pi_{t+1} = r^{-1}\max\{1, r\pi^*(\pi_t/\pi^*)^{\psi}\}$; in terms of
$\hat\pi_t = \log(\pi_t/\pi^*)$ this is, with no approximation,

$$\hat\pi_{t+1} = \max\{-\log(r\pi^*),\; \psi\hat\pi_t\}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Ascari and S. Mavroeidis, "The unbearable lightness of equilibria in a low interest rate environment", *Journal of Monetary Economics* 127:1–17, 2022, <https://doi.org/10.1016/j.jmoneco.2022.01.003>, Section 2.1: equations (1)-(3), the definition of a solution and the restriction to bounded solutions (printed p.3), and the absorbing-state equation in logs (printed p.4); the terms coherent and complete are defined in Section 1 and the abstract (printed pp.1-2).
