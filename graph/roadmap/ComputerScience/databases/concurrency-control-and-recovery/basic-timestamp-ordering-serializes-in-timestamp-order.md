# Basic timestamp ordering serializes committed transactions in timestamp order

Transactions read and write data items, and a history lists their read, write, commit and abort operations, as in [Recoverable, cascadeless and strict schedules](recoverable-cascadeless-and-strict-schedules.md); each transaction reads each data item at most once and writes each data item at most once. The *basic timestamp-ordering* (TO) scheduler gives each transaction $T$ a timestamp $\mathrm{ts}(T)$ when it starts, distinct from the timestamps of all other transactions. For each data item $x$ it keeps the largest timestamp $\mathrm{rts}(x)$ of a transaction whose read of $x$ it has accepted, and the largest timestamp $\mathrm{wts}(x)$ of a transaction whose write of $x$ it has accepted; both start below every timestamp. It handles the operations in the order in which they arrive:

- a read $r_T[x]$ is rejected if $\mathrm{ts}(T) < \mathrm{wts}(x)$, that is, if a younger transaction has already written $x$; otherwise it is accepted, and $\mathrm{rts}(x)$ becomes $\max(\mathrm{rts}(x), \mathrm{ts}(T))$;
- a write $w_T[x]$ is rejected if $\mathrm{ts}(T) < \mathrm{rts}(x)$ or $\mathrm{ts}(T) < \mathrm{wts}(x)$, that is, if a younger transaction has already read or written $x$; otherwise it is accepted, and $\mathrm{wts}(x)$ becomes $\mathrm{ts}(T)$.

A transaction with a rejected operation aborts; it may be restarted as a new transaction, with a new timestamp larger than its old one. The history produced lists the accepted reads and writes, the commits and the aborts in the order in which the scheduler handles them.

Let $H$ be a history produced by basic TO, and let its committed projection be the schedule of the reads and writes of the transactions that commit in $H$, in their order in $H$. Then the committed projection is conflict-equivalent to the serial schedule that runs these transactions one after another in increasing order of their timestamps, the operations of each in their order in $H$.

The history $H$ need not be recoverable: if $\mathrm{ts}(T_1) = 1$ and $\mathrm{ts}(T_2) = 2$, basic TO can produce $w_1[x]\,r_2[x]\,w_2[y]\,c_2$, in which $T_2$ reads $x$ from $T_1$ and commits although $T_1$ has not committed.

## Depends on

- [Recoverable, cascadeless and strict schedules](recoverable-cascadeless-and-strict-schedules.md)
- [Conflict equivalence](../conflict-serializability/conflict-equiv.md)
- [Serial schedule](../conflict-serializability/is-serial.md)

## Proof depends on

- [Serializing along a topological order preserves conflict equivalence](../conflict-serializability/conflict-equiv-serialize.md)
- [Serializing along a complete transaction order gives a serial schedule](../conflict-serializability/is-serial-serialize.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition): Section 2.1, the convention that no transaction reads or writes a data item more than once (p. 26) and the committed projection (p. 30); Section 2.2, serializable histories (p. 32); Section 2.3, the Serializability Theorem (Theorem 2.1) and the remark after its proof that a complete history with an acyclic serialization graph is equivalent to every serial history in a topological order of that graph (pp. 33–34); Section 4.2, the TO rule, Theorem 4.1 (every history produced by a TO scheduler is serializable) with its proof that every edge of the serialization graph goes from a smaller to a larger timestamp, and the remark that a TO execution has the same effect as the serial execution in timestamp order (p. 114); Basic TO, with its largest scheduled read and write timestamps, its rejection of operations that arrive too late, and the restart of a rejected transaction with a larger timestamp (pp. 114–116); the history $w_1[x]\,r_2[x]\,w_2[y]\,c_2$, which Basic TO can produce and which is not recoverable (p. 116). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter2.pdf> <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter4.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 18 slides 18.39 (unique timestamps, larger for newer transactions; timestamp order is the serializability order), 18.40 (the read and write timestamps of a data item), 18.42 (the write rule) and 18.45 (every edge of the precedence graph goes from a smaller to a larger timestamp; the schedule may not be recoverable). <https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf>
