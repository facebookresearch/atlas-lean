# One-copy serializability of multiversion histories

For a multiversion history $H$, let $C(H)$ be the restriction of $H$ to the events of transactions whose commit events occur in $H$. The history $H$ is one-copy serializable (1SR) if there is a complete multiversion history on exactly those committed transactions with the same operation occurrences and the same producing write for each read as in $C(H)$, subject to the following witness conditions. Its transactions are totally ordered, and every event of an earlier transaction precedes every event of a later one. For each read $r_j[x_i]$, either $i=j$ or $T_i$ is the last transaction before $T_j$ in that total order that writes any version of $x$. These are the conditions on a one-copy serial witness. There is no further requirement that the last writer of an item in the witness match the last writer in $C(H)$.

## Depends on

- [Multiversion histories with commit and abort events](multiversion-history-with-terminal-events.md)

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, Concurrency Control and Recovery in Database Systems, Addison-Wesley (1987), authors' free edition, Section 5.2, p. 147, committed projection; p. 148, multiversion equivalence; and p. 150, definitions of one-copy serial and one-copy serializable histories. https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf
