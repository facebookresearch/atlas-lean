# Action-potential-duration restitution stability criterion

In a one-dimensional paced cardiac restitution map where each action potential duration depends on the preceding diastolic interval, a steady 1:1 fixed point is linearly stable when the restitution slope is below one and linearly unstable with negative multiplier below minus one when the slope exceeds one.

**Theorem (Nolasco–Dahlen restitution slope criterion).** Fix a pacing cycle length $T > 0$ and let $f : [0, \infty) \to (0, T)$ be a continuously differentiable, nondecreasing action-potential-duration (APD) restitution curve ($f'(D) \ge 0$ for all $D \ge 0$). Define the discrete paced APD map on $[0, T]$ by

$$A_{n+1} = F(A_n) := f(T - A_n), \qquad D_n = T - A_n.$$

**1. (Existence and uniqueness of 1:1 fixed point.)** There exists a unique fixed point $A^* \in (0, T)$ of $F$, with positive diastolic interval $D^* = T - A^* > 0$.

**2. (Linear stability threshold.)** The derivative of $F$ at $A^*$ is $F'(A^*) = -f'(D^*) \le 0$. Consequently, $A^*$ is locally asymptotically stable whenever $0 \le f'(D^*) < 1$, and linearly unstable (with multiplier $F'(A^*) < -1$, the period-doubling threshold) whenever $f'(D^*) > 1$.

**Proof sketch.** Since $f$ is nondecreasing, $A \mapsto f(T - A)$ is nonincreasing, so $g(A) = A - f(T - A)$ is continuous and strictly increasing on $[0, T]$ with $g(0) = -f(T) < 0$ and $g(T) = T - f(0) > 0$. By the intermediate value theorem and strict monotonicity, $g$ has a unique root $A^* \in (0, T)$, proving (1). By the chain rule, $F'(A^*) = -f'(T - A^*) = -f'(D^*)$, so $|F'(A^*)| < 1$ iff $f'(D^*) < 1$ and $F'(A^*) < -1$ iff $f'(D^*) > 1$, proving (2).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. B. Nolasco and R. W. Dahlen, "A graphic method for the study of alternation in cardiac action potentials", *Journal of Applied Physiology* 25(2) (1968), 191–196, <https://doi.org/10.1152/jappl.1968.25.2.191>.
- M. R. Guevara, G. Ward, A. Shrier, and L. Glass, "Electrical alternans and period-doubling bifurcations", *Computers in Cardiology* (1984), 167–170, <https://www.worldcat.org/oclc/12194225>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 12 (restitution map and slope-1 instability criterion), <https://doi.org/10.1007/978-0-387-79388-7>.
