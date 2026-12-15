# Multiversion timestamp ordering produces one-copy serializable histories

In a multiversion history, as in [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md), each write of a data item creates a version of the item, each read returns one version, and every item has an initial version. The *multiversion timestamp-ordering* (MVTO) scheduler gives each transaction $T$ a timestamp $\mathrm{ts}(T)$, distinct from the timestamps of all other transactions. It tags each version with the timestamp of the transaction that wrote it, the initial versions with a tag below every timestamp, and records for each version the largest timestamp of a transaction that has read it. For an operation of $T$ on an item $x$, let $x_k$ be the version of $x$, among those present when the operation arrives, with the largest tag not exceeding $\mathrm{ts}(T)$. The scheduler handles the operations in the order in which they arrive:

- a read $r_T[x]$ returns $x_k$;
- a write $w_T[x]$ is rejected if a transaction with a timestamp larger than $\mathrm{ts}(T)$ has already read $x_k$, the version that the write would supersede; otherwise, if $x_k$ was written by $T$ itself, the write overwrites it, and if not, the write creates a new version of $x$ tagged $\mathrm{ts}(T)$.

A transaction with a rejected write aborts. The scheduler also tracks commit dependencies: a transaction commits only after every other transaction that wrote a version it read has committed.

Let $H$ be a history produced by MVTO. Then $H$ is one-copy serializable: its committed projection is equivalent, having the same operations and the same reads-from relation, to the one-copy serial history that runs the transactions committed in $H$ one after another in increasing order of their timestamps.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Proof depends on

- [Multiversion serialization graph characterization of one-copy serializability](view-and-multiversion-serializability/multiversion-serialization-graph-characterization-of-1sr.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition): Section 5.2, Theorem 5.4 (a multiversion history is one-copy serializable if and only if its multiversion serialization graph is acyclic for some version order), whose proof shows the committed projection equivalent to the one-copy serial history in any topological order of that graph (pp. 152–153); Section 5.3, MVTO: unique timestamps, versions tagged with their writers' timestamps, a read translated to the version with the largest timestamp not exceeding the reader's, a write rejected when a read of the version it would supersede by a transaction with a larger timestamp has already been processed, and commits delayed until the writers of the versions read have committed (pp. 153–154); properties MVTO1–MVTO4 and Theorem 5.5 (every history produced by MVTO is one-copy serializable), whose proof orders versions by timestamp and shows that every edge of the multiversion serialization graph goes from a smaller to a larger timestamp (pp. 155–156). The book assumes that a transaction reads or writes each data item at most once (Section 2.1, p. 26), so its MVTO has no overwriting of a transaction's own version. <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf> <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter2.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 18 slides 18.39 (timestamp order is the serializability order), 18.55 (versions with write and read timestamps), 18.56 (the MVTO rules, including the overwriting of a transaction's own version) and 18.57 (a write is rejected when a transaction that should read it has already read an older version; the protocol guarantees serializability). <https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf>
