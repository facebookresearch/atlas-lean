# A finite-client criterion for lock-freedom

Consider an initialized shared-memory data structure with a finite collection
of operations. A fixed but arbitrary positive number of threads access it
only by calling those operations, one call at a time per thread. For the
progress condition, threads repeatedly issue calls, with only terminating
code between them. Scheduling need not be fair. Use the interleaving model in
which an unfinished operation can take a step when scheduled, so termination
of a program means that it has no infinite computation.

Lock-freedom of this implementation is equivalent to termination of all its
finite clients. A finite client chooses a positive finite thread count and, for each
thread, a finite sequence of calls with their arguments. It runs those
sequences in parallel from initialization. The lengths may differ, may be
zero and need not be bounded uniformly over clients. The condition applies
to every interleaving, not just to a run with one call per thread.

## Depends on

- [The asynchronous shared-memory model](the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](progress-conditions-for-concurrent.md)

## Sources

- [J. Hoffmann, M. Marmar and Z. Shao, *Quantitative Reasoning for Proving Lock-Freedom*](https://www.cs.cmu.edu/~janh/papers/lockfree2013.pdf), LICS 2013, §II, progress properties, Fig. 2 and Theorem 1 with its proof: client model, finite sequences and the equivalence.
- [A. Gotsman, B. Cook, M. Parkinson and V. Vafeiadis, *Proving That Non-Blocking Algorithms Don't Block*](https://software.imdea.org/~gotsman/papers/lockfree-popl09.pdf), POPL 2009, §3 (termination of commands) and §6.1: nonblocking steps and the convention for termination.
