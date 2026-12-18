# Waiting time under round-robin scheduling

Consider round-robin scheduling of a fixed set of $n \ge 1$ jobs kept in a cyclic ready queue, with time quantum $q > 0$, zero context-switch cost, no new arrivals and no blocking: the job at the head of the queue runs for $q$ time units or until it finishes, and if unfinished it rejoins the tail of the queue. Then every job that has not finished waits at most $(n - 1)q$ time units between the end of one of its quanta and the start of its next.

## Depends on

- [Round-robin ready-queue model](round-robin-ready-queue-model.md)

## Expansion

- Check the waiting bound against a published textbook a reviewer can open, including the assumptions on switching time and on jobs that finish before or exactly at the end of a slice.

## Sources

- Scheduling rule and example: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, [*Operating Systems: Three Easy Pieces*](https://pages.cs.wisc.edu/~remzi/OSTEP/cpu-sched.pdf), Arpaci-Dusseau Books, version 1.10 (2023), Chapter 7, §7.7, pp. 7–9, Figure 7.7.
- Waiting bound: A. Silberschatz, P. B. Galvin and G. Gagne, [*Operating System Concepts*](https://www.os-book.com/OS10/), 10th edition, Wiley, 2018, Chapter 5, §5.3, round-robin scheduling (not read; unverified).
