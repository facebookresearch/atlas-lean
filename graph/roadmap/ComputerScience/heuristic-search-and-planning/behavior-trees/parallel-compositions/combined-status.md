# Combined status of two children

Let $M \in \{1, 2\}$ be a [threshold](threshold.md) and let $a, b \in \{R, S, F\}$ be the [statuses](../return-status.md) that two children return. Their *combined status* is

- for $M = 1$: Success if $a = S$ or $b = S$, Failure if $a = b = F$, and Running otherwise;
- for $M = 2$: Success if $a = b = S$, Failure if $a = F$ or $b = F$, and Running otherwise.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018, <https://arxiv.org/abs/1709.00084>, Section 5.1: Definition 5.1 (behavior trees as triples $\{f_i, r_i, \Delta t\}$ with running, success and failure regions, p. 63), Definitions 5.2–5.4 (sequence, fallback and parallel compositions, pp. 64–66), and Definition 5.5 (finite time successful, p. 66).
