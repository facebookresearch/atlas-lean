# Inflation dynamics near the two steady states

Let $r > 0$, let $R : \mathbb{R} \to (0, \infty)$ be continuously differentiable with $R' > 0$, and let $\Lambda : (0, \infty) \to (0, \infty)$ be continuous. Write
$f(\pi) = R(\pi) - \pi - r$ and consider the perfect-foresight inflation equation

$$\dot\pi = g(\pi),\qquad g(\pi) = \frac{\Lambda(R(\pi))}{R'(\pi)}f(\pi),$$

where $\Lambda = -L/L'$ is the positive ratio from the marginal utility of consumption as a function of the nominal rate. Assume $g$ is locally Lipschitz. Let
$\pi^*$ be a steady state, $f(\pi^*) = 0$, with active policy, $R'(\pi^*) > 1$, and let $\pi^L < \pi^*$ be the largest steady state below $\pi^*$, which exists by
[second steady state of an active Taylor rule](second-steady-state-of-an-active-taylor-rule.md) and the closedness of the zero set of $f$.

1. *Fall into the trap.* There are solutions with $\pi(0) < \pi^*$ arbitrarily close to $\pi^*$ that are strictly decreasing for all $t \ge 0$ and converge to $\pi^L$.
2. *Local uniqueness at the target.* There is $\delta > 0$ such that the only solution with $|\pi(t) - \pi^*| < \delta$ for all $t \ge 0$ is $\pi \equiv \pi^*$.
3. *Local indeterminacy at the trap.* If moreover policy is passive at the trap, $R'(\pi^L) < 1$, there is $\delta > 0$ such that every solution with $|\pi(0) - \pi^L| < \delta$
   converges to $\pi^L$.

*Proof.* The sign of $g$ is that of $f$, since $\Lambda > 0$ and $R' > 0$.

*Part 1.* $f'(\pi^*) = R'(\pi^*) - 1 > 0$, so $f < 0$ just below $\pi^*$. As $f$ has no zero in $(\pi^L, \pi^*)$, $f < 0$ throughout that interval. A solution starting there cannot
reach the rest points $\pi^L$ or $\pi^*$ in finite time, by uniqueness of solutions. So it stays in the interval, $g < 0$ along it, and $\pi$ decreases. Being
bounded below by $\pi^L$, it converges, and its limit is a rest point in $[\pi^L, \pi(0))$, hence $\pi^L$.

*Part 2.* Choose $\delta > 0$ with $f' > 0$ on $[\pi^* - \delta, \pi^* + \delta]$. Then $f > 0$ on $(\pi^*, \pi^* + \delta]$ and $f < 0$ on $[\pi^* - \delta, \pi^*)$. A solution with $\pi(0) \in (\pi^*, \pi^* + \delta)$
increases while it stays in that interval. If it stayed forever it would converge to a rest point in $(\pi^*, \pi^* + \delta]$, of which there is none. So it leaves the
interval, and it cannot cross $\pi^*$. The case $\pi(0) < \pi^*$ is symmetric.

*Part 3.* With $f'(\pi^L) < 0$, choose $\delta$ with $f' < 0$ on $[\pi^L - \delta, \pi^L + \delta]$. Then $g > 0$ below $\pi^L$ and $g < 0$ above it on that interval. Each solution starting in it moves
monotonically toward $\pi^L$, stays in the interval, and converges to the only rest point there, $\pi^L$. $\square$

The source derives this equation as its (15) from the household problem and the Taylor rule, and states parts 1–3 in its Sections III–IV. Under its
Ricardian fiscal rule every solution of the equation is a perfect-foresight equilibrium, with an indeterminate initial price level. That derivation and
that fact are taken from the source as given. The proofs are this page's own.

## Depends on

- [Second steady state of an active Taylor rule](second-steady-state-of-an-active-taylor-rule.md)

## Proof depends on

None.

## Sources

- J. Benhabib, S. Schmitt-Grohé and M. Uribe, "Avoiding liquidity traps", *Journal of Political Economy* 110(3):535–563, 2002, <https://doi.org/10.1086/339713>, Sections II.C, III and IV, equation (15) (printed pp.543–547).
