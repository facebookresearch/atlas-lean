# Sample times of a behavior tree

Let $\Delta t$ be a [time step](time-step.md) and let the initial time $t_0$ be a real number. The *sample time* after $k$ ticks is $t_k = t_0 + k\,\Delta t$, for $k = 0, 1, 2, \dots$ So $t_{k+1} = t_k + \Delta t$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
