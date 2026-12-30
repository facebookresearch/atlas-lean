# State of a behavior tree after a number of ticks

Let $T = (f, r)$ be a [behavior tree](behavior-tree.md) on a set $X$ of states, let $x \in X$ and let $k \ge 0$ be an integer. The *state after $k$ ticks* from the start $x$ is $f^k(x)$, the result of applying the update $f$ to $x$ exactly $k$ times.

So the states $x_k = f^k(x)$ solve the difference equation $x_{k+1} = f(x_k)$ with $x_0 = x$. The return map $r$ plays no part: the updates go on after the tree has returned Success or Failure.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
