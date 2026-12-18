# Snapshot isolation excludes fuzzy rereads

In a multiversion history under snapshot isolation, two reads of the same item by a transaction $T$ return the same version if $T$ does not write that item between the reads. In particular, an update or deletion committed by a distinct transaction between those reads cannot change what $T$ sees on its second read, even if $T$ later commits. This excludes the fuzzy-read anomaly $A_2$, not the broader $P_2$ pattern of a read followed by another transaction's write to the same item before the reader finishes.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md)

## Proof depends on

None.

## Sources

- H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, and P. O'Neil, A Critique of ANSI SQL Isolation Levels, ACM SIGMOD (1995), conference proceedings version, Section 2.2 (P2 and A2) and Section 4.2 (discussion after Remark 8 and Remark 10). https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf
