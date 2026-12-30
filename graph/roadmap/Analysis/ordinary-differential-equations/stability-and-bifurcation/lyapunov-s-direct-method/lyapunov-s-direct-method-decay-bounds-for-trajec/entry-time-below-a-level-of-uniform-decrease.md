# Entry time and trapping below a level of uniform decrease

Let $f \colon [0, \infty) \to \mathbb{R}$ be differentiable, with a one-sided derivative at $0$. Let $c \in \mathbb{R}$ and $\delta > 0$ be such that $f'(t) \le -\delta$ at
every $t \ge 0$ with $f(t) \ge c$.

1. If $f(s) < c$ for some $s \ge 0$, then $f(t) < c$ for all $t \ge s$.
2. $f(t) < c$ for all $t > \max\{0, (f(0) - c) / \delta\}$.

The strict inequalities make the statement applicable to open sublevel sets. The bound $f(t) \le c$ for all large $t$, without a value for the time, is
[A barrier bounds a function from above eventually](../eventually-le-of-deriv-le.md).

## Expansion

The page on one-sided derivatives, listed below, states 1 and 2 for a function that is only continuous, with a bound on a left derivative. With a bound on a right derivative only the version with $\le$ in place of $<$ holds. It remains to compare the statement with a textbook account of finite entry into a sublevel set.

## Depends on

None.

## Proof depends on

- [Entry and trapping below a level with one-sided derivatives](entry-and-trapping-with-one-sided-derivatives.md), item 1

## Sources

- The result is derived here.
