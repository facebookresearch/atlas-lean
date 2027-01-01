# Right child of a parallel composition

Let $X$ and $Y$ be sets. A *right child* is a [behavior tree](../behavior-tree.md) $(f, r)$ on the set $X \times Y$ of states whose update never changes the first coordinate: for every state $x = (x^1, x^2)$, the first coordinate of $f(x)$ is $x^1$.

The second coordinate of $f(x)$ and the return value $r(x)$ may depend on both coordinates of $x$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
