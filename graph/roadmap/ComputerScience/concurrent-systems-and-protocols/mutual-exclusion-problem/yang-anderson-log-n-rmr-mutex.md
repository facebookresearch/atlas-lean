# Yang–Anderson O(log N) remote-reference mutual exclusion from reads and writes

Using only atomic reads and writes, a binary arbitration tree of local-spinning two-process locks solves starvation-free mutual exclusion for $N$ processes with $O(\log N)$ remote memory references per entry and exit.

**Theorem (Yang and Anderson, 1995).** Consider $N$ processes, each repeatedly executing a noncritical section, an entry section, a critical section that always terminates, and an exit section, and communicating only by atomic reads and writes of shared variables. Complexity is measured in the distributed shared-memory model: each shared variable is local to at most one process and remote to all others, and an operation is *remote* if it accesses a remote variable. Programs execute under weak fairness, and a process may halt in its noncritical section. The Yang–Anderson algorithm, which places their two-process algorithm at every internal node of a balanced binary arbitration tree whose leaves are the processes, satisfies

1. mutual exclusion: at most one process is in its critical section at any time;
2. starvation freedom: each process in its entry section eventually executes its critical section;
3. each process performs $O(\log N)$ remote operations in each execution of its entry and exit sections, under any amount of contention, provided each spin variable is placed in the memory module local to the process that busy-waits on it (the DSM placement of the algorithm); in particular every busy-waiting loop reads only a variable local to the waiting process. This bounds remote operations, not the number of steps: waiting in the entry section can take unboundedly many local steps, and entry is starvation-free under weak fairness, not wait-free.

## Expansion

At each node, the two-process algorithm uses, for each side, a variable announcing the competitor, a tie-breaker variable $T$ written by both competitors, and for each process $i$ a spin variable $P[i]$ local to $i$, on which only $i$ busy-waits. A process records its identifier, writes $T$, and then waits on $P[i]$ until the rival has either updated the tie-breaker or finished its critical section; the rival, on exit, writes $P[\cdot]$ of a waiting process to release it. Each two-process entry and exit performs a constant number of remote operations, so a path of length $\lceil \log_2 N \rceil$ costs $O(\log N)$.

Correctness is proved with unless and leads-to assertions (safety by invariants, progress under weak fairness), first for the two-process algorithm and then for its composition in the tree, following the arbitration-tree structure of Kessels's algorithm. The paper also gives a fast-path variant that combines the tree with Lamport's fast mutual exclusion algorithm to obtain $O(1)$ remote operations in the absence of contention.

Key unstated prerequisites needed before this node is ready for formalization:

- The mutual exclusion problem with starvation freedom, and the weak-fairness semantics of programs
- The distributed shared-memory cost model and the definition of a remote operation
- Composition of two-process mutual exclusion along a binary arbitration tree and the inductive correctness argument

## Depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Proof depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Sources

- Jae-Heon Yang and James H. Anderson, "A fast, scalable mutual exclusion algorithm", *Distributed Computing* 9(1), 1995, pp. 51–60, [https://doi.org/10.1007/BF01784242](https://doi.org/10.1007/BF01784242) (Section 3).
- Jae-Heon Yang and James H. Anderson, "A Fast, Scalable Mutual Exclusion Algorithm", authors' revised manuscript (October 1993, revised November 1994), [https://www.cs.unc.edu/~anderson/papers/dc95.pdf](https://www.cs.unc.edu/~anderson/papers/dc95.pdf) (Section 2, definitions and cost model; Section 3 and Figure 1, the algorithm and its complexity).
