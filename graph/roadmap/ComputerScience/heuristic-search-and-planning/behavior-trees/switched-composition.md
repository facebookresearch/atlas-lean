# Switched composition of two behavior trees

Let $T_1 = (f_1, r_1)$ and $T_2 = (f_2, r_2)$ be [behavior trees](behavior-tree.md) on the same set $X$ of states and with the same time step, and let $s \in \{R, S, F\}$ be a [status](return-status.md). The *composition that switches on $s$* is the behavior tree $T_0 = (f_0, r_0)$ on $X$, with this time step, that has

$$(r_0, f_0)(x) = \begin{cases}(r_2, f_2)(x) & \text{if } r_1(x) = s,\\ (r_1, f_1)(x) & \text{otherwise.}\end{cases}$$

So the second child takes over exactly at the states at which the first returns $s$, and it is evaluated at that same state. The choice is made anew at every tick. The composition that switches on Success is the [sequence](sequence-composition.md), and the one that switches on Failure is the [fallback](fallback-composition.md).

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
