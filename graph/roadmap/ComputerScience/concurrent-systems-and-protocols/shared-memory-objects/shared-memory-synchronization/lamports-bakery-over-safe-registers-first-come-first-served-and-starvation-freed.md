# Lamport's bakery over safe registers: first-come-first-served and starvation freedom

Consider Lamport's bakery algorithm for $N$ processes whose single-writer registers $\mathit{choosing}[i]$ and $\mathit{number}[i]$ are safe, so a read overlapping a write of the same register may return any value, and whose processes may fail and recover. It has all three of the following properties.

1. **Mutual exclusion.** In every reachable state, two processes in their critical sections are the same process.
2. **First come, first served.** In a finite execution from the initial state, suppose process $i$ is waiting in its L2–L3 loop at time $t_1$, having completed its doorway, and process $k$ is in its noncritical section at a time $t_2\ge t_1$. If $k$ is in its critical section at time $t_3\ge t_2$, then at some time in $(t_1,t_3]$ process $i$ is in its critical section or has failed.
3. **Starvation freedom.** In an infinite execution from the initial state that is weakly fair for each process's steps other than leaving its noncritical section and failing, and that has only finitely many failures, every process that is trying at some time and does not fail afterwards enters its critical section at a later time.

## Sources

- Leslie Lamport, ["A New Solution of Dijkstra's Concurrent Programming Problem"](https://lamport.azurewebsites.net/pubs/bakery.pdf), *Communications of the ACM* 17(8):453–455, 1974, p. 454 for the failure model and first-come-first-served property, and Assertions 1–3 with the following paragraph on pp. 454–455.
