# Waiting time under round-robin scheduling

Consider round-robin scheduling of a fixed set of $n \ge 1$ jobs kept in a cyclic ready queue, with time quantum $q > 0$, zero context-switch cost, no new arrivals and no blocking: the job at the head of the queue runs for $q$ time units or until it finishes, and if unfinished it rejoins the tail of the queue. Then every job that has not finished waits at most $(n - 1)q$ time units between the end of one of its quanta and the start of its next. Here $q$ is the length, in time units, of the quantum of the linked ready-queue model.

## Depends on

- [Round-robin ready-queue model](round-robin-ready-queue-model.md)

## Expansion

- State the operational model this statement uses, from a source that settles it; the linked ready-queue model gives only the rotation and the quantum as a whole number of timer-interrupt intervals. The missing rules are: the head job runs for one quantum or until it finishes, whichever comes first; an unfinished job rejoins the tail of the queue; a finished job leaves the queue; switching between jobs costs nothing; the set of jobs is fixed, with no arrivals and no blocking; and the quantum is a length $q>0$ in time units.
- Check the waiting bound against a published textbook a reviewer can open, including the assumptions on switching time and on jobs that finish before or exactly at the end of a slice.

## Sources

- Scheduling rule and example: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, [*Operating Systems: Three Easy Pieces*](https://pages.cs.wisc.edu/~remzi/OSTEP/cpu-sched.pdf), Arpaci-Dusseau Books, version 1.10 (2023), Chapter 7, §7.7, pp. 7–9, Figure 7.7.
- Waiting bound: A. Silberschatz, P. B. Galvin and G. Gagne, [*Operating System Concepts*](https://www.os-book.com/OS10/), 10th edition, Wiley, 2018, Chapter 5, §5.3, round-robin scheduling (not read; unverified).
