# Snapshot isolation with first-committer-wins

Consider a finite multiversion history with a total order on its events, in which each item has an initial version available before any transaction starts. All timestamps belong to a common total order. Each transaction $T$, including a write-only transaction, receives a start timestamp $s_T$ at a start event that precedes all its reads and writes and its commit or abort event, if any. The history is admitted by snapshot isolation with first-committer-wins exactly when it obeys the following read and commit rules.

A read of an item by $T$ uses the version created by its own last preceding write to that item, if any. Otherwise, among the committed transactions that wrote the item and have commit timestamp strictly less than $s_T$, select the one with the largest commit timestamp and use its final version of the item. If there is no such transaction, use the initial version. A version may record that an item is absent.

At a commit attempt by $T$, assign a candidate timestamp $c$ strictly greater than every start timestamp and every candidate commit timestamp assigned at earlier events in the history. For each transaction $V$, let $W_V$ be the set of items it wrote. The attempt fails exactly when a distinct transaction $U$ has already committed at a timestamp $c_U$ with $s_T\le c_U<c$ and $W_T\cap W_U\ne\varnothing$. On failure, $T$ aborts at the attempt event; otherwise, $T$ commits at that event with timestamp $c$. Versions written by a transaction that aborts are never available to other transactions.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Proof depends on

None.

## Sources

- H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, and P. O'Neil, A Critique of ANSI SQL Isolation Levels, ACM SIGMOD (1995), conference proceedings version, Section 4.2. https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf
