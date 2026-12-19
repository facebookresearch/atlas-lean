# Dangerous structures in non-serializable SI histories

Let $H$ be a multiversion history produced under snapshot isolation, with start and completion timestamps from a strictly advancing event counter, where every item read and every predicate-based read $r_j(P : \mathrm{Vset}(P))$ of each transaction $T_j$ observes the committed state as of $\mathrm{start}(T_j)$, adjusted for $T_j$'s own prior writes: for each item $x$, the version read or selected in $\mathrm{Vset}(P)$ is $T_j$'s own most recent prior write to $x$ if $T_j$ has already written $x$ (placed at $x_j$ in $\ll_x$ upon commit), and otherwise the version of $x$ committed most recently before $\mathrm{start}(T_j)$ (or the initial version $x_0$ if none). Let $\mathrm{DSG}(H)$ be the dependency serialization graph of $H$ with respect to the commit-order version order $\ll_x$ on each data item $x$ (ordering the initial version $x_0$ least, even when no initializing transaction $T_0$ is a vertex of $\mathrm{DSG}(H)$, followed by the committed versions of $x$ in the order of their installing transactions' commit times).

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

- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Definition 1.1 (p. 495), Section 1.2 (p. 499), Section 2.1 (pp. 502–504), and Section 2.2, Theorem 2.1 (p. 506); open copy: <https://www.cse.iitb.ac.in/infolab/Data/Courses/CS632/2017/2016/2015/2009/Papers/p492-fekete.pdf>; the theorem and its proof are also reproduced on Dennis Shasha's page for the paper, <https://cs.nyu.edu/~shasha/papers/serializablesnap>.
- A. Adya, B. Liskov, and P. O'Neil, [*Generalized Isolation Level Definitions*](https://doi.org/10.1109/ICDE.2000.839388), *Proceedings of the 16th International Conference on Data Engineering (ICDE)*, IEEE Computer Society, 2000, pp. 67–78, Section 5.3; open copy: <https://www.cs.cornell.edu/courses/cs6411/2018sp/papers/icde00.pdf>.
