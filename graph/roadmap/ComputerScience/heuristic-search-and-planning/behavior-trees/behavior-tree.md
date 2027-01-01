# Behavior tree

Let $X$ be a set, whose elements are called states, and let $\Delta t$ be a [time step](time-step.md). A *behavior tree* on $X$ with time step $\Delta t$ is a pair $T = (f, r)$ of maps:

- the *update* $f : X \to X$, which defines the difference equation $x_{k+1} = f(x_k)$ with time step $t_{k+1} = t_k + \Delta t$;
- the *return map* $r : X \to \{R, S, F\}$, which returns [Running, Success or Failure](return-status.md).

At the state $x_k$ the tree returns $r(x_k)$, the status before the update. The two maps are arbitrary. The [state-space formulation](behavior-tree-in-the-state-space-formulation.md) takes $X = \mathbb{R}^n$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
