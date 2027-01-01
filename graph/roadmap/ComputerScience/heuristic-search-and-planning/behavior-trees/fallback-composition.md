# Fallback composition of two behavior trees

Let $T_1 = (f_1, r_1)$ and $T_2 = (f_2, r_2)$ be [behavior trees](behavior-tree.md) on the same set $X$ of states and with the same time step, and let $\mathcal{F}_1$ be the [failure region](running-success-and-failure-regions.md) of $T_1$. The *fallback* $T_0 = \mathrm{Fallback}(T_1, T_2)$ is the behavior tree $(f_0, r_0)$ on $X$, with this time step, that has

$$(r_0, f_0)(x) = \begin{cases}(r_2, f_2)(x) & \text{if } x \in \mathcal{F}_1,\\ (r_1, f_1)(x) & \text{otherwise.}\end{cases}$$

This is the [composition that switches on Failure](switched-composition.md): the second child runs only at the states at which the first fails, and the fallback fails exactly where both do.

Longer fallbacks are nested: $\mathrm{Fallback}(T_1, T_2, T_3) = \mathrm{Fallback}(T_1, \mathrm{Fallback}(T_2, T_3))$. The [other bracketing](switch-on-assoc.md) gives the same tree.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
