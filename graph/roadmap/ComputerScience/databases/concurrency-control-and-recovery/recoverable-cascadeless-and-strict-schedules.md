# Recoverable, cascadeless and strict schedules

This node collects recoverability classes of transaction histories with commit and abort.

## Expansion

1. **Abort-aware reads-from.** The finite history records each read's source. Define the rule that supplies these sources from the event order: a read of $x$ by $T_j$ reads from a distinct $T_i$ when it follows a write of $x$ by $T_i$, $T_i$ has not aborted before the read, and every transaction that wrote $x$ between that write and the read has aborted before the read. Apply this rule to the read sources in the RC and ACA definitions.
2. **Strict schedules.** Define ST on arbitrary histories, without assuming a lock trace: when a write of $x$ precedes another transaction's read or write of $x$, the writer must commit or abort before that later access.
3. **Inclusions and incomparability.** Prove $\mathrm{ST}\subsetneq\mathrm{ACA}\subsetneq\mathrm{RC}$. Verify that $w_1[x]\,w_2[x]\,c_1\,c_2$ is ACA but not ST and that $w_1[x]\,r_2[x]\,c_1\,c_2$ is RC but not ACA. For incomparability with conflict serializability, verify that $w_1[x]\,r_2[x]\,c_2\,c_1$ is conflict-serializable but not RC and that $w_1[x]\,w_2[x]\,w_2[y]\,c_2\,w_1[y]\,c_1$ is RC but not conflict-serializable, with distinct items $x$ and $y$ in the latter witness. Here $w_i[z]$ and $r_i[z]$ denote a write and a read of item $z$ by $T_i$, and $c_i$ denotes its commit.
4. **Conflict serializability under strict two-phase locking.** Specify the read/write projection of the termination-aware trace, including how aborted and unfinished transactions are treated, and show that the projected schedule satisfies the hypotheses of the existing strict two-phase locking theorem.

## Depends on


- [Operation of a schedule](../conflict-serializability/op.md)
- [Strict two-phase schedules](../two-phase-locking/strict-two-phase.md)
- [Finite transaction history with recorded read sources](history-with-recorded-read-sources.md)
- [Recoverable schedule](recoverable-schedule.md)
- [Cascadeless schedule](cascadeless-schedule.md)

## Proof depends on


- [Strict two-phase locking theorem](../two-phase-locking/conflict-serializable-2.md)
- [Termination lock retention implies strictness](lock-retention-implies-strictness.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 2.4: reads-from, RC, ACA and ST (pp. 34–35), Theorem 2.2 (ST ⊂ ACA ⊂ RC, proper) and the incomparability of SR with each class (p. 35); Section 3 (Strict 2PL produces strict executions, pp. 59–60). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter2.pdf> <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 17 slides 17.28–17.30 (recoverable and cascadeless schedules; every cascadeless schedule is recoverable). <https://www.db-book.com/slides-dir/PDF-dir/ch17.pdf>
- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 18 slide 18.10 (strict two-phase locking ensures recoverability and avoids cascading roll-backs). <https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf>
