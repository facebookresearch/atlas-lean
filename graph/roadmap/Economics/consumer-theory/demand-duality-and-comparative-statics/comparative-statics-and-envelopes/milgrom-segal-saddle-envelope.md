# Milgrom-Segal saddle-point envelope theorem

For concave–convex saddle-point problems on compact convex sets, the saddle value has one-sided derivatives given by max–min and min–max of the parameter derivative over the sets of saddle strategies. This yields envelope formulas for Lagrangian problems.

**Setting.** Let $X,Y$ be nonempty compact convex subsets of normed spaces and $f:X\times Y\times[0,1]\to\mathbb{R}$ continuous, with $f(\cdot,y,t)$ concave and $f(x,\cdot,t)$ convex. Assume $f_t$ exists and is continuous on $X\times Y\times[0,1]$. Let $V(t)=\max_{x\in X}\min_{y\in Y}f(x,y,t)=\min_{y}\max_{x}f(x,y,t)$ and let $X^*(t)\times Y^*(t)$ be the set of saddle points.

**Theorem (Milgrom and Segal 2002).** $V$ is absolutely continuous, and for $t\in(0,1)$

$$
V'(t^+)=\max_{x\in X^*(t)}\min_{y\in Y^*(t)}f_t(x,y,t),\qquad V'(t^-)=\min_{x\in X^*(t)}\max_{y\in Y^*(t)}f_t(x,y,t).
$$

In particular $V$ is differentiable at $t$ when $f_t(\cdot,\cdot,t)$ is constant on $X^*(t)\times Y^*(t)$.

## Expansion

- The minimax theorem gives the equality of max–min and min–max and a nonempty compact convex saddle set.
- Compare $V(t+h)$ with $f$ at saddle strategies of $t$: fixing $x\in X^*(t)$ bounds $V(t+h)$ below, fixing $y\in Y^*(t)$ bounds it above.
- Upper hemicontinuity of the saddle sets in $t$ and continuity of $f_t$ turn these bounds into the one-sided derivative formulas.
- Absolute continuity follows since $|f_t|$ is bounded on the compact domain.

## Depends on

- [Milgrom-Segal envelope theorem](milgrom-segal-envelope-theorem.md)

## Proof depends on

- [Milgrom-Segal envelope theorem](milgrom-segal-envelope-theorem.md)
- [Danskin's theorem for max functions](danskin-max-function-derivative.md)

## Sources

- [Milgrom and Segal (2002), Envelope Theorems for Arbitrary Choice Sets, Econometrica 70, 583–601](https://doi.org/10.1111/1468-0262.00296)
