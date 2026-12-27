# Iris adequacy

Take an expression in the ML-like language with a shared heap and fork. Suppose its
basic-update weakest precondition for a first-order predicate on return values is
derivable from truth in the Iris base logic. Starting with that expression alone in
any heap, after any finite number of steps every thread has either returned a value
or can still take a step. If the main thread has returned, its value satisfies the
predicate.

## Idea

The safety guarantee applies even to a thread created by a fork. The return-value
guarantee singles out the main thread: the weakest precondition gives each new
thread the trivial postcondition. Neither guarantee requires all threads to finish.

## Statements

- [Adequacy of Iris weakest preconditions](adequacy-of-basic-update-wp.md)
- [Thread-pool reduction in Iris](iris-thread-pool-reduction.md)
- [Thread steps in the Iris heap language](iris-heap-language.md)
- [Basic-update weakest preconditions in Iris](iris-basic-update-weakest-preconditions.md)
- [Preservation of weakest preconditions across a thread pool](iris-pool-preservation.md)
- [Finite-execution entailments for Iris weakest preconditions](iris-finite-execution-entailments.md)

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §6.1 and Figure 12 (pp. 44–45), §6.3.4 (p. 49) and §6.4, Theorem 6 (pp. 50–51).
