# Multiversion timestamp ordering produces one-copy serializable histories

In a multiversion history, as in [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md), each write of a data item creates a version of the item, written by the transaction that issues the write, each read returns one version, and the history contains an initial transaction $T_0$, committed in it, that writes the initial version $x_0$ of every data item $x$ before any other operation, so every read returns a version written by a transaction. Each transaction reads each data item at most once and writes each data item at most once.

The *multiversion timestamp-ordering* (MVTO) scheduler gives each transaction $T$ a timestamp $\mathrm{ts}(T)$, distinct from the timestamps of all other transactions, with $\mathrm{ts}(T_0)$ below every other timestamp. It tags each version with the timestamp of the transaction that wrote it, so the initial versions, written by $T_0$, carry the smallest tag. It handles the operations in the order in which they arrive:

- a read $r_T[x]$ returns the version of $x$, among those present when the read arrives, with the largest tag not exceeding $\mathrm{ts}(T)$;
- a write $w_T[x]$ is rejected if the scheduler has already handled a read $r_U[x]$ of a transaction $U$ that returned a version of $x$ whose tag is smaller than $\mathrm{ts}(T)$, with $\mathrm{ts}(T) < \mathrm{ts}(U)$: the new version would invalidate that read; otherwise the write creates a new version of $x$ tagged $\mathrm{ts}(T)$.

A transaction with a rejected write aborts. The scheduler also tracks commit dependencies: a transaction commits only after every other transaction that wrote a version it read has committed.

Let $H$ be a history produced by MVTO. Then $H$ is one-copy serializable: its committed projection is equivalent, having the same operations and the same reads-from relation, to the one-copy serial history that runs the transactions committed in $H$ one after another in increasing order of their timestamps, $T_0$ first.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Proof depends on

- [Multiversion serialization graph characterization of one-copy serializability](view-and-multiversion-serializability/multiversion-serialization-graph-characterization-of-1sr.md)
- [Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents](acyclic-mvsg-topological-order-gives-one-copy-serial-history.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition): Section 2.1, the convention that no transaction reads or writes a data item more than once (p. 26); Section 5.1, each write in a multiversion history of the form $w_i[x_i]$, creating the writer's own version (p. 145); Section 5.2, multiversion histories, with condition (3), by which a transaction reads a version only after it has been written, and footnote 3, which, to ensure condition (3), includes in the examples an initializing transaction $T_0$ that creates the initial version of each data item (p. 147), the remark that no versions are overwritten (p. 148), and Theorem 5.4 with its proof (pp. 152–153); Section 5.3, MVTO: unique timestamps, versions tagged with their writers' timestamps, a read translated to the version with the largest timestamp not exceeding the reader's, a write $w_i[x]$ rejected when a read $r_j[x_k]$ with $\mathrm{ts}(T_k) < \mathrm{ts}(T_i) < \mathrm{ts}(T_j)$ has already been processed, since the write would invalidate that read, and commits delayed until the writers of the versions read have committed (pp. 153–154), with examples in which $T_0$ writes the initial version $x_0$ and $\mathrm{ts}(T_i) = i$, so that $T_0$ has the smallest timestamp (p. 154); properties MVTO1–MVTO4 of every history produced by MVTO over $\{T_0, \dots, T_n\}$, MVTO2 saying that every read $r_k[x_j]$ follows the write $w_j[x_j]$ and that $\mathrm{ts}(T_j) \le \mathrm{ts}(T_k)$, and Theorem 5.5 (every history produced by MVTO is one-copy serializable), whose proof orders versions by timestamp and shows that every edge of the multiversion serialization graph goes from a smaller to a larger timestamp (pp. 155–156). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter2.pdf> <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 18 slides 18.39 (timestamp order is the serializability order), 18.55 (versions with write and read timestamps), 18.56 (the MVTO read rule and the rejection of a write) and 18.57 (a write is rejected when a transaction that should read it has already read an older version; the protocol guarantees serializability). <https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf>
