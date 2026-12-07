# Parallel composition of behavior trees

This page defines how two behavior trees in the state-space formulation, each acting on its own part of the state, run in parallel as one tree. It also says how the return status of the combined tree depends on a success threshold.

In the state-space formulation, a behavior tree is a triple $T_i = (f_i, r_i, \Delta t)$. Here $f_i$ defines the difference equation $x_{k+1} = f_i(x_k)$ for the state $x_k$ at time $t_k$, with time step $t_{k+1} = t_k + \Delta t$. The map $r_i$ returns Running, Success or Failure. All trees share the time step. The trees $T_1$ and $T_2$ are the children of the composed tree $T_0$. The threshold $M \in \{1, 2\}$ is the number of children that must succeed for $T_0$ to succeed.

**Definition.** When the state splits as $x = (x^1, x^2)$ with $T_1$ acting only on $x^1$ and $T_2$ only on $x^2$, $T_0 = \mathrm{Parallel}(T_1, T_2)$ applies both, and returns Success when one child succeeds (threshold $M = 1$) or when both succeed ($M = 2$), Failure when both fail ($M = 1$) or one fails ($M = 2$), and Running otherwise.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1, Definition 5.4 (Parallel compositions of BTs).
