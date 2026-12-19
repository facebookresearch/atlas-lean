# Independent recovery in atomic commitment

Suppose a process fails during an atomic commitment protocol. It is capable of *independent recovery* from that failure if, during recovery, it can decide Commit or Abort without sending messages to or receiving messages from any other process.

## Depends on

- [Sites and failures in atomic commitment](commitment-sites-and-failures.md)
- [Atomic commitment specification](atomic-commitment-specification.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter7.pdf), Addison-Wesley, 1987, §7.3, p. 225, discussion of Scenario II.
- L. Alvisi, [*Atomic Commit*](https://www.cs.utexas.edu/~lorenzo/corsi/cs371d/08F/notes/week3.pdf), CS 371D, University of Texas at Austin, Fall 2008, PDF p. 2, lower right.
