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

*Proof.*

*Part 2.* Write $D = \theta u' + (1-\theta)c' > 0$. Differentiating,

$$z' = \frac{u'c'D + \theta(1-\theta)(u - c)(u'c'' - c'u'')}{D^2} .$$

On $(0, q^*)$, $u' > c'$, so $u - c$ is strictly increasing from $u(0) - c(0) = 0$, and $u - c > 0$ on $(0, q^*]$. Also $u'c'' \ge 0$ and $-c'u'' > 0$. So both terms of the numerator are
positive on $(0, q^*]$, and $z' > 0$ there. At $q = 0$ the second term vanishes and the first is positive. Finally, $z(0) = 0$ because $u(0) = c(0) = 0$.

*Part 1.* Take first $\theta < 1$.

- *Unconstrained problem.* The objective is the Nash product of the two surpluses $S_b = u(q) - \phi d$ and $S_s = \phi d - c(q)$. At an interior solution,
  - the first-order condition in $d$ gives $\theta S_s = (1-\theta)S_b$;
  - the condition in $q$ gives $\theta S_su'(q) = (1-\theta)S_bc'(q)$.

  Hence $u'(q) = c'(q)$, so $q = q^*$ and $\phi d = \theta c(q^*) + (1-\theta)u(q^*)$. At $q^*$, $u' = c'$ makes $z(q^*) = \theta c(q^*) + (1-\theta)u(q^*)$. So this is feasible exactly when $m \ge m^*$.

- *Binding constraint.* For $m < m^*$ the constraint $d \le m$ binds. The logarithm of the objective, $\theta\ln S_b + (1-\theta)\ln S_s$, is concave where both surpluses are positive,
  because $u$ is concave and $c$ convex. Since the unconstrained maximizer is infeasible, the maximizer lies on $d = m$.
  With $d = m$, the condition in $q$ is $\theta[\phi m - c(q)]u'(q) = (1-\theta)[u(q) - \phi m]c'(q)$, which rearranges to $\phi m = z(q)$. By part 2, $z$ maps $[0, q^*]$ strictly increasingly onto
  $[0, z(q^*)]$, so there is exactly one solution in $[0, q^*)$. Neither case involves the seller's money.

- *Full buyer power.* For $\theta = 1$, read the problem as maximizing $S_b$ subject to $S_s \ge 0$ and $d \le m$. Then $\phi d = c(q)$, and $z = c$. The buyer takes $q^*$ if $c(q^*) \le \phi m$,
  and otherwise spends $d = m$ on the $q$ with $c(q) = \phi m$.

*Part 3.* For $m' \ge m^*_{t+1}$ the objective is a constant plus $(\beta\phi_{t+1} - \phi_t)m'$. This is strictly increasing and unbounded when $\phi_t < \beta\phi_{t+1}$, so no maximizer exists. $\square$

The source states part 1 as equations (6)–(8) and the sign of (11), and part 3 as the argument after (15). The source's further argument shows that $V_t$ is strictly
concave below $m^*$, that next period's money holdings are degenerate in every equilibrium, and that equilibrium reduces to the difference equation (18). That
argument is held. The proofs are this page's own.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lagos and R. Wright, "A unified framework for monetary theory and policy analysis", *Journal of Political Economy* 113(3):463–484, 2005, <https://doi.org/10.1086/429804>, Sections II–III, equations (1)–(16) (printed pp.465–471).
