# Snapshot isolation and the write-skew anomaly

This node collects a versioned model of snapshot isolation and its relation to the named anomalies.

## Expansion

State and prove lost-update prevention as a separate result under first-committer-wins, using Berenson et al., Sections 4.1–4.2. Specify which transactions must commit: the loss of a committed update is distinct from the bare P4 operation pattern, which can contain a tentative write by a transaction that aborts.

## Depends on


- [Operation of a schedule](../conflict-serializability/op.md)
- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md)

## Proof depends on

- [Snapshot isolation excludes dirty reads](snapshot-isolation-no-dirty-reads.md)
- [Snapshot isolation excludes fuzzy rereads](snapshot-isolation-no-fuzzy-reads.md)
- [A write-skew history under snapshot isolation](snapshot-isolation-write-skew-witness.md)

## Sources

- A Critique of ANSI SQL Isolation Levels (Berenson, Bernstein, Gray, Melton, O'Neil, O'Neil), SIGMOD 1995, Section 4.2 (snapshot isolation, first-committer-wins, the write-skew history H5) and Table 4 (anomalies possible under each isolation type). <https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf>
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, *Making snapshot isolation serializable*, ACM TODS 30(2), 2005, Section 1.1 and Definition 1.1 (p. 495). <https://cs.nyu.edu/~shasha/papers/serializablesnap>
