# Atomic words with compare-and-swap

In the asynchronous shared-memory model, take a finite number of threads and
interleave their steps in program order on one memory. There is no fairness
requirement. In this sequentially consistent model, each of the following
accesses to an allocated word is one indivisible step:

- A read yields the word's current value without modifying it.
- A write replaces that value with its argument.
- A compare-and-swap with expected value $a$ and proposed value $b$ tests the
  current value against $a$. Equality makes the operation store $b$ and report
  success, even if $a=b$. Inequality leaves the word alone and reports failure.

## Depends on

- [The asynchronous shared-memory model](the-asynchronous-shared-memory-model.md)

## Sources

- [V. Vafeiadis, *Shape-Value Abstraction for Verifying Linearizability*](https://people.mpi-sws.org/~viktor/papers/vmcai2009-shapevalue.pdf), VMCAI 2009, §1 (limitations) and §2: sequential consistency and the two outcomes of compare-and-swap.
- [A. Gotsman, B. Cook, M. Parkinson and V. Vafeiadis, *Proving That Non-Blocking Algorithms Don't Block*](https://software.imdea.org/~gotsman/papers/lockfree-popl09.pdf), POPL 2009, §2 (example), §3 (programming language) and §6.1, Definitions 2 and 3: atomic word accesses and scheduling.
- [M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent Objects*](https://cs.brown.edu/~mph/HerlihyW90/p463-herlihy.pdf), ACM TOPLAS 12(3), 1990, §5.1, p. 482: read and write specifications.
