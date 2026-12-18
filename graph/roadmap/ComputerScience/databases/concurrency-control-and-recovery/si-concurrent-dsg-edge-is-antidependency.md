# Concurrent dependency edges under snapshot isolation are antidependencies

Let $H$ be a multiversion history executed under snapshot isolation, with start and completion timestamps from a strictly advancing event counter, and let $\mathrm{DSG}(H)$ be its dependency serialization graph with respect to the commit-order version order on each data item (where committed versions of an item are ordered by the commit times of their installing transactions, with the initial version least).

If there is a directed edge $T_m \to T_n$ in $\mathrm{DSG}(H)$ and $T_m$ and $T_n$ are concurrent, then $T_m \xrightarrow{\mathrm{rw}} T_n$ (neither $T_m \xrightarrow{\mathrm{wr}} T_n$ nor $T_m \xrightarrow{\mathrm{ww}} T_n$ can hold between concurrent transactions).

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](snapshot-isolation-and-the-write-skew-anomaly.md)
- [Transactional lifetime and concurrent transactions](transactional-lifetime-and-concurrent-transactions.md)
- [Dependency serialization graph of a multiversion history](dependency-serialization-graph.md)

## Proof depends on

None.

## Sources

- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Section 2.1 (pp. 502–503) and Section 2.2, Remark 2.1 and Lemma 2.3 (p. 505).
