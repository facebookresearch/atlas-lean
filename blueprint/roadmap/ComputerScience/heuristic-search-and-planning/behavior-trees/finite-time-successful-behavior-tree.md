# Finite time successful behavior tree

This page defines when a behavior tree in the state-space formulation reaches success in bounded time from a set of initial states. The question is which starting states lead the tree to success, and within what time.

In the state-space formulation, a behavior tree is a triple $T = (f, r, \Delta t)$. Here $f : \mathbb{R}^n \to \mathbb{R}^n$ defines the difference equation $x_{k+1} = f(x_k)$ with time step $t_{k+1} = t_k + \Delta t$. The map $r : \mathbb{R}^n \to \{R, S, F\}$ returns Running, Success or Failure. The running region $\mathcal{R}$ is the set of states $x$ with $r(x) = R$, and the success region $\mathcal{S}$ is the set of states $x$ with $r(x) = S$. The initial state is $x(0)$. The time at which the state started at $x(0)$ enters $\mathcal{S}$ is $\tau'(x(0))$, and $\tau$ is a fixed bound on that time.

**Definition.** A tree is **finite time successful** with region of attraction $\mathcal{R}' \subseteq \mathcal{R}$ and time bound $\tau$ if from every $x(0) \in \mathcal{R}'$ the state stays in $\mathcal{R}'$ until it enters $\mathcal{S}$ at some time $\tau'(x(0)) \le \tau$.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1, Definition 5.5 (Finite time successful), p. 66.
