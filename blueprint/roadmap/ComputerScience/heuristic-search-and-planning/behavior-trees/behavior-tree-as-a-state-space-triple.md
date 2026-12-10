# Behavior tree as a state-space triple

This page defines a behavior tree in the state-space formulation, which treats a behavior tree as a discrete-time dynamical system. It says which data make up a tree, how the tree executes, and how its return status divides the state space.

Here $i \in \mathbb{N}$ is the index of the tree, $\mathbb{R}^n$ is the state space, $\Delta t$ is a time step, and $x_k = x(t_k)$ is the system state at time $t_k$. The return values $R$, $S$, $F$ stand for Running, Success and Failure.

**Definition.** In the state-space formulation, a **behavior tree** is a triple $T_i = (f_i, r_i, \Delta t)$, where $f_i : \mathbb{R}^n \to \mathbb{R}^n$ defines the difference equation $x_{k+1} = f_i(x_k)$ with time step $t_{k+1} = t_k + \Delta t$, and $r_i : \mathbb{R}^n \to \{R, S, F\}$ returns Running, Success or Failure. The **running**, **success** and **failure regions** $\mathcal{R}_i$, $\mathcal{S}_i$, $\mathcal{F}_i$ are the preimages of $R$, $S$, $F$; they partition the state space. All trees share the state space and the time step.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1, Definition 5.1 (Behavior Tree), p. 63.
