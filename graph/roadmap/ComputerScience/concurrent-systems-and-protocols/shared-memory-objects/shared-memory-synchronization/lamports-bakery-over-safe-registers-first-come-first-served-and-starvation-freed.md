# Lamport's bakery over safe registers: first-come-first-served and starvation freedom

Consider [Lamport's bakery algorithm over safe registers](../../mutual-exclusion-and-deadlock/bakery-algorithm/safe-bakery-lts.md), including its [safe reads, local steps, failures and recovery](../../mutual-exclusion-and-deadlock/bakery-algorithm/safe-bakery-step.md), for $N$ processes whose single-writer registers $\mathit{choosing}[i]$ and $\mathit{number}[i]$ are safe, so a read overlapping a write of the same register may return any value. It has all three of the following properties.

1. **Mutual exclusion.** In every reachable state, two processes in their critical sections are the same process.
2. **First come, first served.** In a finite execution from [the initial state](../../mutual-exclusion-and-deadlock/bakery-algorithm/safe-bakery-init.md), suppose process $i$ is [waiting in its L2–L3 loop](../../mutual-exclusion-and-deadlock/bakery-algorithm/waiting-2.md) at time $t_1$, having completed its doorway, and process $k$ is in its noncritical section at a time $t_2\ge t_1$. If $k$ is in its critical section at time $t_3\ge t_2$, then at some time in $(t_1,t_3]$ process $i$ is in its critical section or has failed.
3. **Starvation freedom.** In an infinite execution from [the initial state](../../mutual-exclusion-and-deadlock/bakery-algorithm/safe-bakery-init.md) that is [weakly fair](../../distributed-execution-models/weakly-fair.md) for each process's [`step` label](../../mutual-exclusion-and-deadlock/bakery-algorithm/safe-bakery-label.md)—its steps other than the `request` that leaves its noncritical section and `fail`—and that has only finitely many failures, every process that is [trying](../../mutual-exclusion-and-deadlock/bakery-algorithm/is-trying.md) at some time and does not fail afterwards enters its critical section at a later time.

## Proof sketch

If the earlier process is still waiting with its ticket fixed when the later process chooses a ticket, the later process takes a larger ticket. The later process then waits on the earlier one, whose (ticket, name) pair is smaller, until the earlier process has entered its critical section or failed. Once failures stop, tickets of processes behind a waiting process increase, so the waiting process eventually holds the minimum (ticket, identifier) pair among those trying.

## Sources

- Leslie Lamport, [A New Solution of Dijkstra's Concurrent Programming Problem](https://lamport.azurewebsites.net/pubs/bakery.pdf), Communications of the ACM 17(8) (1974), pp. 453–455, especially p. 454 for the failure model and first-come-first-served property, and pp. 454–455, Assertions 1–3 and the following paragraph.
