# Behavior tree in the state-space formulation

Let $n \ge 0$ be an integer and let $\Delta t$ be a [time step](time-step.md). In the state-space formulation, a *behavior tree* is a triple $T = (f, r, \Delta t)$, where $f : \mathbb{R}^n \to \mathbb{R}^n$ defines the difference equation $x_{k+1} = f(x_k)$ with time step $t_{k+1} = t_k + \Delta t$, and $r : \mathbb{R}^n \to \{R, S, F\}$ returns [Running, Success or Failure](return-status.md).

So it is a [behavior tree](behavior-tree.md) whose set of states is $\mathbb{R}^n$. No continuity of $f$ or $r$ is assumed.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
