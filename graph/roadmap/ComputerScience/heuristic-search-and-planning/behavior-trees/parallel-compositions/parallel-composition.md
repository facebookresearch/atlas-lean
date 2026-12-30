# Parallel composition of two behavior trees

Let $X$ and $Y$ be sets, let $T_1 = (f_1, r_1)$ be a [left child](left-child.md) and $T_2 = (f_2, r_2)$ a [right child](right-child.md) on $X \times Y$ with the same time step, and let $M \in \{1, 2\}$ be a [threshold](threshold.md). So $T_1$ changes only the first coordinate of the state $x = (x^1, x^2)$, and $T_2$ only the second. The *parallel composition* $T_0 = \mathrm{Parallel}(T_1, T_2)$ with threshold $M$ is the behavior tree $(f_0, r_0)$ on $X \times Y$, with this time step, that applies both:

- $f_0(x)$ has the first coordinate of $f_1(x)$ and the second coordinate of $f_2(x)$;
- $r_0(x)$ is the [combined status](combined-status.md) of $r_1(x)$ and $r_2(x)$ for the threshold $M$.

So $T_0$ returns Success when at least one child succeeds ($M = 1$) or when both succeed ($M = 2$), Failure when both fail ($M = 1$) or at least one fails ($M = 2$), and Running otherwise. Both children are evaluated at the same state $x$, and each may read both coordinates.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
