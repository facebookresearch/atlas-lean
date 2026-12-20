# Abreu stick-and-carrot punishments in oligopoly

In repeated symmetric Cournot oligopoly, the harshest symmetric punishment consists of one period of very high output followed by a return to the best sustainable symmetric output, and this punishment supports the most collusive symmetric outcome.

**Setting.** $n\ge 2$ identical firms repeat a Cournot stage game with discount factor $\delta\in(0,1)$ and outputs in $[0,\infty)$. Let $\pi(q)$ be per-firm profit when all produce $q$ and $\pi^d(q)$ the best one-shot deviation profit against $q$. Assume $\pi$ is continuous with $\pi(q)\to-\infty$ as $q\to\infty$, $\pi^d$ is continuous, nonnegative and nonincreasing on outputs at least the static Cournot output, and $\pi^d\ge\pi$. Attention is on strongly symmetric subgame-perfect equilibria, with values normalized by $1-\delta$.

**Theorem (Abreu 1986).** There are outputs $x\ge z$ such that the most severe strongly symmetric punishment is the path $(x,z,z,\dots)$, restarted after any deviation, with value $v^-=(1-\delta)\pi(x)+\delta\pi(z)$, and the incentive constraints are

$$
\pi^d(x)-\pi(x)\le\delta\big(\pi(z)-\pi(x)\big),\qquad \pi^d(z)-\pi(z)\le\delta\big(\pi(z)-\pi(x)\big).
$$

The best strongly symmetric equilibrium path is constant at $z$, the most profitable output satisfying the second constraint; when monopoly output is not sustainable, both constraints bind.

## Depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

None.

## Expansion

- Optimal penal codes: any equilibrium path is sustainable iff no one-shot deviation beats the deviation profit plus the continuation of the worst punishment.
- Front-loading losses into one stick period while keeping the continuation as high as possible minimizes the punishment value subject to its own incentive constraint.
- Writing both constraints with the restart rule gives the two displayed inequalities with a common right-hand side.
- The best collusive path and the worst punishment are jointly determined, and continuity plus $\pi\to-\infty$ give existence.

## Sources

- Dilip Abreu, Extremal equilibria of oligopolistic supergames, Journal of Economic Theory 39(1) (1986), 191-225: [doi:10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6)
