# Round-robin ready-queue model

In **round-robin scheduling**, one processor serves the jobs in a queue in cyclic order, giving each job a turn of at most a fixed time quantum $q$.

The model here takes $q > 0$ and assumes that all $n \ge 1$ jobs are ready at the outset, each listed once in the queue. Each requires a positive amount of processor time. Durations are real numbers. No more jobs arrive, no job blocks and switching jobs takes no time.

A turn starts by taking the first job out of the queue. If its remaining processing time is $r$, the turn lasts $\min(r,q)$ time units. For $r \le q$ the job finishes, even if part of the quantum goes unused. For $r > q$ the job returns to the back of the queue with $r-q$ units left. If the queue is empty after this update, the schedule ends. Otherwise the next turn starts immediately, even if the same job runs again.

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, [*Operating Systems: Three Easy Pieces*](https://pages.cs.wisc.edu/~remzi/OSTEP/cpu-sched.pdf), Arpaci-Dusseau Books, version 1.10 (2023), Chapter 7, §7.1 (p. 2, workload assumptions) and §7.7 (pp. 7–9, cyclic turns and Figure 7.7). The book states the cyclic rule in words, measures a quantum in whole timer-interrupt periods and discusses switching costs. The positive real quantum and job lengths, the zero switching cost, and the rules for a job that finishes before or exactly at the end of its quantum are this page's own conventions.
