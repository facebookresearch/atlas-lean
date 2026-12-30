# Running, success and failure regions of a behavior tree

Let $T = (f, r)$ be a [behavior tree](behavior-tree.md) on a set $X$ of states. The *region* of a [status](return-status.md) $s \in \{R, S, F\}$ is the set $\{x \in X : r(x) = s\}$ of the states at which $T$ returns $s$. The regions of $R$, $S$ and $F$ are the *running region* $\mathcal{R}$, the *success region* $\mathcal{S}$ and the *failure region* $\mathcal{F}$ of $T$.

Every state lies in exactly one of these three regions, and a region may be empty.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
