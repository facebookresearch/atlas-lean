# Snapshot isolation excludes dirty reads

In a multiversion history under snapshot isolation, if a read by $T$ returns a version written by a distinct transaction $U$, then $U$ committed strictly before $T$'s start timestamp. In particular, the version-sensitive dirty-read phenomenon $P_1$ cannot occur: a transaction cannot read a version written by another transaction that has not yet committed. This also excludes $A_1$, the case in which the writer aborts and the reader commits.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md)

## Proof depends on

None.

## Sources

- H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, and P. O'Neil, A Critique of ANSI SQL Isolation Levels, ACM SIGMOD (1995), conference proceedings version, Section 2.2 (P1 and A1) and Section 4.2 (proof of Remark 8 and Remark 10). https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf
