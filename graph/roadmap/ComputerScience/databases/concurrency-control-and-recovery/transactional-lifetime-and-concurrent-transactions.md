# Transactional lifetime and concurrent transactions

Consider a multiversion history $H$ in which time is measured by a counter that advances whenever any transaction starts, commits, or aborts. Each transaction $T_i$ in $H$ receives a start time $\mathrm{start}(T_i)$ and a completion time $\mathrm{complete}(T_i)$ in a linearly ordered set of timestamps, with $\mathrm{start}(T_i) < \mathrm{complete}(T_i)$, such that all start and completion times of transactions in $H$ are pairwise distinct. When $T_i$ commits, its completion time $\mathrm{complete}(T_i)$ is also written $\mathrm{commit}(T_i)$.

The *transactional lifetime* of a transaction $T_i$ is the closed interval $[\mathrm{start}(T_i), \mathrm{complete}(T_i)]$. Two transactions $T_1$ and $T_2$ are *concurrent* if their transactional lifetimes overlap:

$$
[\mathrm{start}(T_1), \mathrm{complete}(T_1)] \cap [\mathrm{start}(T_2), \mathrm{complete}(T_2)] \neq \emptyset.
$$

A transaction $T_1$ *completely precedes* a transaction $T_2$ if $\mathrm{complete}(T_1) < \mathrm{start}(T_2)$.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Proof depends on

None.

## Sources

- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Section 1.1 and Definition 1.1 (p. 495), and Remark 2.1 (p. 505); open copy: <https://www.cse.iitb.ac.in/infolab/Data/Courses/CS632/2017/2016/2015/2009/Papers/p492-fekete.pdf>.
