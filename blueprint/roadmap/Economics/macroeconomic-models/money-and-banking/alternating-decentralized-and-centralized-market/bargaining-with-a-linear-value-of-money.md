# Bargaining with a linear value of money

Let $u, c$ be twice continuously differentiable on $[0, \infty)$ with $u(0) = c(0) = 0$, $u' > 0$, $c' > 0$, $u'' < 0$ and $c'' \ge 0$, and let $q^* > 0$ satisfy $u'(q^*) = c'(q^*)$. In a day meeting, a buyer
with $m \ge 0$ dollars meets a seller. Both continuation values at night are linear in money with slope $\phi > 0$. Generalized Nash bargaining with buyer power
$\theta \in (0, 1]$ then solves

$$\max_{q \ge 0,\ 0 \le d \le m}\ [u(q) - \phi d]^\theta[\phi d - c(q)]^{1-\theta}$$

over trades with both surpluses nonnegative. Let

$$z(q) = \frac{\theta c(q)u'(q) + (1-\theta)u(q)c'(q)}{\theta u'(q) + (1-\theta)c'(q)} .$$

1. *Bargaining solution.* Let $m^* = z(q^*)/\phi$.
   - If $m \ge m^*$, then $q = q^*$ and $\phi d = \theta c(q^*) + (1-\theta)u(q^*) = z(q^*)$.
   - If $m < m^*$, then $d = m$ and $q$ is the unique $q \in [0, q^*)$ with $\phi m = z(q)$.

   The solution does not depend on the seller's money.

2. *Monotonicity.* $z$ is strictly increasing on $[0, q^*]$, with $z(0) = 0$.
3. *Friedman-rule bound.* In the centralized market, an agent chooses next period's money $m'$ to maximize $-\phi_tm' + \beta V_{t+1}(m')$, with $\beta \in (0, 1)$. Here
   $V_{t+1}(m') = v_{t+1}(m') + \phi_{t+1}m'$, and $v_{t+1}$ is constant for $m' \ge m^*_{t+1}$. If $\phi_t < \beta\phi_{t+1}$, this problem has no solution. So every equilibrium has $\phi_t \ge \beta\phi_{t+1}$.

The source states part 1 as equations (6)–(8) and the sign of (11), and part 3 as the argument after (15). The source's further argument shows that $V_t$ is strictly concave below $m^*$, that next period's money holdings are degenerate in every equilibrium, and that equilibrium reduces to the difference equation (18); that argument is not stated on this page.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lagos and R. Wright, "A unified framework for monetary theory and policy analysis", *Journal of Political Economy* 113(3):463–484, 2005, <https://doi.org/10.1086/429804>, Sections II–III, equations (1)–(16) (printed pp.465–471).
