# Dangerous structures in non-serializable SI histories

Let $H$ be a multiversion history produced under snapshot isolation, with start and completion timestamps from a strictly advancing event counter, and let $\mathrm{DSG}(H)$ be its dependency serialization graph with respect to the commit-order version order on each data item (where committed versions of an item are ordered by the commit times of their installing transactions, with the initial version least).

If $H$ is not serializable (that is, $H$ does not satisfy Isolation Level PL-3), then $\mathrm{DSG}(H)$ contains at least one directed cycle, and in every directed cycle of $\mathrm{DSG}(H)$ there exist three consecutive transactions $T_1, T_2, T_3$ along the cycle (with $T_1 = T_3$ possible, when the cycle has length $2$) such that $T_1$ and $T_2$ are concurrent with an antidependency edge $T_1 \xrightarrow{\mathrm{rw}} T_2$, and $T_2$ and $T_3$ are concurrent with an antidependency edge $T_2 \xrightarrow{\mathrm{rw}} T_3$.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](snapshot-isolation-and-the-write-skew-anomaly.md)
- [Transactional lifetime and concurrent transactions](transactional-lifetime-and-concurrent-transactions.md)
- [Dependency serialization graph of a multiversion history](dependency-serialization-graph.md)
- [Isolation Level PL-3](pl3-serializability.md)

## Proof depends on

- [Start precedes commit along dependency edges under snapshot isolation](si-dsg-edge-start-before-commit.md)
- [Concurrent dependency edges under snapshot isolation are antidependencies](si-concurrent-dsg-edge-is-antidependency.md)

## Sources

- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Definition 1.1 (p. 495), Section 2.1 (pp. 502–504), and Section 2.2, Theorem 2.1 (p. 506); the theorem and its proof are also reproduced on Dennis Shasha's page for the paper, <https://cs.nyu.edu/~shasha/papers/serializablesnap>.
- A. Adya, B. Liskov, and P. O'Neil, [*Generalized Isolation Level Definitions*](https://doi.org/10.1109/ICDE.2000.839388), *Proceedings of the 16th International Conference on Data Engineering (ICDE)*, IEEE Computer Society, 2000, pp. 67–78, Section 5.3.
