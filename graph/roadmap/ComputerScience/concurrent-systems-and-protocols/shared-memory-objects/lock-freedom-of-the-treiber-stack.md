# Lock-freedom of the Treiber stack

Let any fixed positive number of threads repeatedly choose between push and
pop on one initially empty Treiber stack without node reuse. Each thread
waits for its call to return before issuing the next one. Push arguments
are arbitrary data values. Use sequentially consistent atomic words and
allow any scheduler, including one that suspends a thread indefinitely.

In every infinite execution of this client, infinitely many calls return.
This is a guarantee for the threads collectively, not a requirement that a
particular thread complete its call.

## Depends on

- [The Treiber stack without node reuse](treiber-stack-without-node-reuse.md)
- [Atomic words with compare-and-swap](atomic-words-with-compare-and-swap.md)
- [The asynchronous shared-memory model](the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](progress-conditions-for-concurrent.md)

## Proof depends on

- [Loop bound for finite Treiber stack clients](treiber-stack-loop-bound.md)
- [A finite-client criterion for lock-freedom](finite-client-criterion-for-lock-freedom.md)

## Sources

- [A. Gotsman, B. Cook, M. Parkinson and V. Vafeiadis, *Proving That Non-Blocking Algorithms Don't Block*](https://software.imdea.org/~gotsman/papers/lockfree-popl09.pdf), POPL 2009, §2, Fig. 1 and client $C(m)$; §4.1, through (4.10): lock-freedom under arbitrary scheduling.
- [J. Hoffmann, M. Marmar and Z. Shao, *Quantitative Reasoning for Proving Lock-Freedom*](https://www.cs.cmu.edu/~janh/papers/lockfree2013.pdf), LICS 2013, §II, Theorem 1, §§III and V–VI: proof via termination of finite clients with multiple calls per thread.
