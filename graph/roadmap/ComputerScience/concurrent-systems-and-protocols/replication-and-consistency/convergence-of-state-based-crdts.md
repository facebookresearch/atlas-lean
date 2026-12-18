# Convergence of state-based CRDTs

Consider a state-based replicated object whose payloads form a join-semilattice, whose merge is join, and whose updates are inflationary. Assume that every update delivered to a correct replica is eventually delivered to every correct replica, and that every method execution terminates. Then the object is strongly eventually consistent: correct replicas with the same set of delivered update occurrences give the same answers to every query.

## Depends on

- [Monotonic semilattice objects](monotonic-semilattice-objects.md)
- [Strong eventual consistency](strong-eventual-consistency.md)

## Sources

- M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free replicated data types", *SSS 2011*, LNCS 6976, Springer, 2011; INRIA research report RR-7687, Theorem 2.1
