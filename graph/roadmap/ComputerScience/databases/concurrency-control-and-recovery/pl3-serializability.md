# Isolation Level PL-3

Let $H$ be a multiversion history equipped with a version order $\ll$, and let $\mathrm{DSG}(H)$ be its dependency serialization graph. The following isolation phenomena are defined for $H$:

- *G1a (aborted reads)*: $H$ contains an aborted transaction $T_1$ and a committed transaction $T_2$ such that $T_2$ reads a version of some data item (directly or in the version set of a predicate-based read) created by $T_1$.
- *G1b (intermediate reads)*: $H$ contains a committed transaction $T_2$ that reads a version of some data item $x$ (directly or in the version set of a predicate-based read) created by another transaction $T_1 \neq T_2$ that is not $T_1$'s final write to $x$.
- *G1c (circular information flow)*: $\mathrm{DSG}(H)$ contains a directed cycle consisting exclusively of $\mathrm{wr}$- and $\mathrm{ww}$-dependency edges.
- *G1*: $H$ exhibits at least one of G1a, G1b, or G1c.
- *G2 (antidependency cycles)*: $\mathrm{DSG}(H)$ contains a directed cycle having at least one $\mathrm{rw}$-antidependency edge.

A multiversion history $H$ satisfies *Isolation Level PL-3* (Adya, Liskov, and O'Neil's specification of serializability) if $H$ exhibits neither G1 nor G2.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Dependency serialization graph of a multiversion history](dependency-serialization-graph.md)

## Proof depends on

None.

## Sources

- A. Adya, B. Liskov, and P. O'Neil, [*Generalized Isolation Level Definitions*](https://doi.org/10.1109/ICDE.2000.839388), *Proceedings of the 16th International Conference on Data Engineering (ICDE)*, IEEE Computer Society, 2000, pp. 67–78, Sections 5.2 and 5.3; open copy: <https://www.cs.cornell.edu/courses/cs6411/2018sp/papers/icde00.pdf>.
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, and D. Shasha, [*Making Snapshot Isolation Serializable*](https://doi.org/10.1145/1071610.1071615), *ACM Transactions on Database Systems* 30(2), 2005, pp. 492–528, Section 2.2 (p. 505); open copy: <https://www.cse.iitb.ac.in/infolab/Data/Courses/CS632/2017/2016/2015/2009/Papers/p492-fekete.pdf>.
