# A valid big-M bound for an indicator inequality

Let $X\subseteq\mathbb R^n$ be the domain of $x$, and suppose $a^{\mathsf T}x-b\le M$ for every $x\in X$. For $x\in X$ and $z\in\{0,1\}$, the implication $z=1\implies a^{\mathsf T}x\le b$ is equivalent to the single row $a^{\mathsf T}x\le b+M(1-z)$.

At $z=1$ the row is the required inequality. At $z=0$ it holds throughout $X$ by the bound on $M$. An arbitrary small $M$ can wrongly exclude an off-state point. The formulation enforces an implication, not its converse: $z=0$ is allowed even when the inequality holds.

## Depends on

- [Mixed-integer linear programs and their relaxations](mixed-integer-linear-program.md)

## Proof depends on

None.

## Sources

- MOSEK, [*Modeling Cookbook*, version 3.4.0, chapter 9](https://docs.mosek.com/modeling-cookbook/mio.html), §9.1.3, indicator constraints.
