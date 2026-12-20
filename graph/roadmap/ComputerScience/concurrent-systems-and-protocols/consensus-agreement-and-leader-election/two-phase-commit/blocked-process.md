# A blocked process in atomic commitment

At a given point in an execution of an atomic commitment protocol, a process is *blocked* if it is up, has not yet decided and cannot decide Commit or Abort until a failure is repaired. A process running its recovery procedure counts as up. A process that is still down does not count as blocked.

## Depends on

- [Sites and failures in atomic commitment](commitment-sites-and-failures.md)
- [Atomic commitment specification](atomic-commitment-specification.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter7.pdf), Addison-Wesley, 1987, §7.3, pp. 225 to 226, Scenarios I and II; §7.5, p. 246, proof of Theorem 7.4.
- L. Alvisi, [*Atomic Commit*](https://www.cs.utexas.edu/~lorenzo/corsi/cs371d/08F/notes/week3.pdf), CS 371D, University of Texas at Austin, Fall 2008, PDF p. 7, upper left.
