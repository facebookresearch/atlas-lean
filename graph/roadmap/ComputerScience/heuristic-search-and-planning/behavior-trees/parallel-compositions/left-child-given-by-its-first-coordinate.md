# Left child given by its first coordinate

Let $X$ and $Y$ be sets, let $g : X \times Y \to X$ and $r : X \times Y \to \{R, S, F\}$ be maps, and let $\Delta t$ be a [time step](../time-step.md). The *left child given by $g$ and $r$* is the behavior tree on $X \times Y$ with time step $\Delta t$, update $(x^1, x^2) \mapsto (g(x^1, x^2), x^2)$ and return map $r$.

It is a [left child](left-child.md), and [every left child is of this form](left-child-eta.md). For example, a behavior tree $(f_1, r_1)$ on $X$ becomes the left child given by $g(x^1, x^2) = f_1(x^1)$ and $r(x^1, x^2) = r_1(x^1)$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
