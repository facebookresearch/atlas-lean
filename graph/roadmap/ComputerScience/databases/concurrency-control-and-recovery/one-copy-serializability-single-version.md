# Serial single-version witnesses for one-copy serializability

Let $H$ be a multiversion history in which each transaction's internal order compares each of its reads with its own write of the same item, if it has such a write. Then $H$ is one-copy serializable if and only if its committed projection $C(H)$ has the following single-version witness. The witness uses exactly the committed transactions of $H$, with all their original operation occurrences on data items and their internal orders preserved. These transactions are totally ordered, with all operations of an earlier transaction preceding all operations of a later one. For every read of an item $x$, the witness has a preceding write of $x$, and its last such write is the same operation occurrence as the write that produced the read's version in $C(H)$. Here the preceding writes of $x$ are totally ordered because each transaction writes $x$ at most once. A write that provides an initial version is matched in the same way as any other write. No separate comparison of final writes is required.

## Depends on

- [Multiversion histories with commit and abort events](multiversion-history-with-terminal-events.md)
- [One-copy serializability of multiversion histories](one-copy-serializability.md)

## Proof depends on

- [Monoversion image of a multiversion history](monoversion-image.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, Concurrency Control and Recovery in Database Systems, Addison-Wesley (1987), authors' free edition, Section 5.2, p. 149, equivalence between multiversion and single-version histories, and Theorem 5.3, pp. 150–151. https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf
