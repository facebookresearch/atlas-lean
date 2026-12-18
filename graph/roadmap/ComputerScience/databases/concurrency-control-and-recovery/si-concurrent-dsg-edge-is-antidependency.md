# Concurrent dependency edges under snapshot isolation are antidependencies

Let $H$ be a multiversion history executed under snapshot isolation, with start and completion timestamps from a strictly advancing event counter, where every item read and every predicate-based read $r_j(P : \mathrm{Vset}(P))$ of each transaction $T_j$ observes the committed state as of $\mathrm{start}(T_j)$, adjusted for $T_j$'s own prior writes: for each item $x$, the version read or selected in $\mathrm{Vset}(P)$ is $T_j$'s own most recent prior write to $x$ if $T_j$ has already written $x$ (placed at $x_j$ in $\ll_x$ upon commit), and otherwise the version of $x$ committed most recently before $\mathrm{start}(T_j)$ (or the initial version $x_0$ if none). Let $\mathrm{DSG}(H)$ be the dependency serialization graph of $H$ with respect to the commit-order version order $\ll_x$ on each data item $x$ (ordering the initial version $x_0$ least, even when no initializing transaction $T_0$ is a vertex of $\mathrm{DSG}(H)$, followed by the committed versions of $x$ in the order of their installing transactions' commit times).

If there is a directed edge $T_m \to T_n$ in $\mathrm{DSG}(H)$ and $T_m$ and $T_n$ are concurrent, then $T_m \xrightarrow{\mathrm{rw}} T_n$ (neither $T_m \xrightarrow{\mathrm{wr}} T_n$ nor $T_m \xrightarrow{\mathrm{ww}} T_n$ can hold between concurrent transactions).

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation and the write-skew anomaly](snapshot-isolation-and-the-write-skew-anomaly.md)
- [Transactional lifetime and concurrent transactions](transactional-lifetime-and-concurrent-transactions.md)
- [Dependency serialization graph of a multiversion history](dependency-serialization-graph.md)

## Proof depends on

None.

## Sources

- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Definition 1.1 (p. 495), Section 1.2 (p. 499), Section 2.1 (pp. 502–503), and Section 2.2, Remark 2.1 and Lemma 2.3 (p. 505); open copy: <https://www.cse.iitb.ac.in/infolab/Data/Courses/CS632/2017/2016/2015/2009/Papers/p492-fekete.pdf>.
