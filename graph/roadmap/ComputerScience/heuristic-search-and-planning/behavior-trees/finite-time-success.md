# Finite time success of a behavior tree

Let $T$ be a [behavior tree](behavior-tree.md) with time step $\Delta t$, [running region](running-success-and-failure-regions.md) $\mathcal{R}$ and success region $\mathcal{S}$, and let $A$ be a set of states. The tree $T$ is *finite time successful* on $A$ if $A \subseteq \mathcal{R}$ and there is a real number $\tau$ such that, from every start $x \in A$, the [state after some number](state-after-a-number-of-ticks.md) $k \ge 0$ of ticks with $k\,\Delta t \le \tau$ lies in $\mathcal{S}$, while the states after $0, \dots, k - 1$ ticks lie in $A$.

That is, $T$ is [finite time successful with region of attraction $A$ and time bound $\tau$](finite-time-successful-within.md) for some $\tau$. One $\tau$ serves all starts, while $k$ may depend on $x$. If $A$ is empty, the condition holds. A [common bound on the number of ticks](finite-time-successful-iff-tick-bound.md) is an equivalent condition.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
