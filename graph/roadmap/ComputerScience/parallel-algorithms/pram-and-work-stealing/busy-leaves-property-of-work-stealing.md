# Busy-leaves property of randomized work stealing

Every execution of the Blumofe–Leiserson randomized work-stealing scheduler on a fully strict multithreaded computation maintains the busy-leaves property: at every step, every extant leaf thread of the activation tree is currently being executed by a processor.

Consider a fully strict multithreaded computation (every dependency join edge from a thread goes to its parent in the spawn tree), as in [the time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md), executed on $P \ge 1$ processors by the Blumofe–Leiserson work-stealing algorithm where each processor maintains a ready deque of threads, pushes and pops locally at the bottom (LIFO), and steals from the top (FIFO) of a randomly chosen victim deque.

At any time step $t$ of the execution, call a thread *extant* if it has been spawned and has not yet terminated, and call an extant thread a *leaf* if it has no extant child threads in the spawn tree.

**Lemma (Busy-leaves property — Blumofe and Leiserson, Section 4, Lemma 4 and Theorem 5).** At every step $t$ of any $P$-processor execution of the Blumofe–Leiserson work-stealing algorithm on a fully strict multithreaded computation, every extant leaf thread is currently assigned to a processor (equivalently, every thread sitting in any processor's ready deque has at least one extant descendant).

## Proof sketch

Blumofe and Leiserson's deque structural lemma (Section 4, Lemma 4) shows by induction on execution steps that for every processor $p$ currently executing a thread $\Gamma_0$ with deque threads $\Gamma_1, \dots, \Gamma_k$ ordered from bottom to top, each $\Gamma_i$ ($1 \le i \le k$) is the parent of $\Gamma_{i-1}$ in the spawn tree (and for $1 \le i < k$, $\Gamma_i$ has not been worked on since spawning $\Gamma_{i-1}$). Because every living thread in any deque therefore has an extant child (namely $\Gamma_{i-1}$), no leaf thread can ever sit in any processor's ready deque. Moreover, in a fully strict computation no leaf thread can stall on an unresolved join dependency (which can come only from a child). Consequently every extant leaf thread is ready and not in any deque, so it must currently be assigned to a processor.

## Depends on

- [Computation DAG](../work-span-model-and-brent-s-theorem/dag.md)
- [Time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md)

## Proof depends on

- [Structural lemma of the non-blocking work stealer](structural-lemma-of-the-non-blocking-work-stealer.md)

## Sources

- R. D. Blumofe and C. E. Leiserson, "Scheduling Multithreaded Computations by Work Stealing", *Journal of the ACM* 46(5):720–748, 1999, [doi:10.1145/324133.324234](https://doi.org/10.1145/324133.324234), Section 4, Lemma 4 and Theorem 5.
