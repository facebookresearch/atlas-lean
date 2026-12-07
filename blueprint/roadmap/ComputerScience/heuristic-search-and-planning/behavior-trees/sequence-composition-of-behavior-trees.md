# Sequence composition of behavior trees

This page defines how two behavior trees in the state-space formulation combine in sequence into one tree. It says which child gives the dynamics and the return status of the combined tree at each state.

In the state-space formulation, a behavior tree is a triple $T_i = (f_i, r_i, \Delta t)$. Here $f_i : \mathbb{R}^n \to \mathbb{R}^n$ defines the difference equation $x_{k+1} = f_i(x_k)$ for the state $x_k \in \mathbb{R}^n$ at time $t_k$, with time step $t_{k+1} = t_k + \Delta t$. The map $r_i : \mathbb{R}^n \to \{R, S, F\}$ returns Running, Success or Failure. The success region $\mathcal{S}_i$ is the set of states $x$ with $r_i(x) = S$. All trees share the state space and the time step. The trees $T_1$ and $T_2$ are the children of the composed tree $T_0 = (f_0, r_0, \Delta t)$.

**Definition.** $T_0 = \mathrm{Sequence}(T_1, T_2)$ has $(r_0, f_0)(x) = (r_2, f_2)(x)$ if $x \in \mathcal{S}_1$, and $(r_0, f_0)(x) = (r_1, f_1)(x)$ otherwise: the second child runs only once the first has succeeded, and the sequence succeeds only when both have. Longer compositions are nested: $\mathrm{Sequence}(T_1, T_2, T_3) = \mathrm{Sequence}(T_1, \mathrm{Sequence}(T_2, T_3))$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1, Definition 5.2 (Sequence compositions of BTs).
