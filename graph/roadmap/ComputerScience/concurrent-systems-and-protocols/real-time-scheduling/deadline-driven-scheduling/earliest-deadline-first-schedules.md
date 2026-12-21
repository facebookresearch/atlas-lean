# Earliest-deadline-first schedules

Let $\sigma$ be a [preemptive schedule](preemptive-schedules-of-jobs-on-one-processor.md) of the jobs $J_1, \dots, J_n$, $J_j = (r_j, e_j, d_j)$, on one processor. Job $J_j$ *completes* at the least time $C_j \ge r_j$ at which the Lebesgue measure of $\{t < C_j : \sigma(t) = j\}$ equals $e_j$, and never if there is no such time; it is *active* at time $t$ if $r_j \le t$ and it has not completed by $t$. The schedule $\sigma$ is an *earliest-deadline-first* (EDF) schedule if, for almost every time $t$, whenever some job is active at $t$, the job executed at $t$ is an active job whose deadline is the least among the deadlines of the active jobs; ties between equal deadlines are broken arbitrarily. In particular an EDF schedule is work-conserving: the processor is idle only when no job is active. Applied to the jobs of periodic tasks, with the deadline of a request at the next request of the same task, this is the deadline-driven algorithm of Liu and Layland.

## Depends on

- [Preemptive schedules of jobs on one processor](preemptive-schedules-of-jobs-on-one-processor.md)

## Sources

- M. Sojka, *Deadline-driven scheduling*, lecture slides for Real-Time Systems, Czech Technical University in Prague, 22 November 2023, <https://rtime.felk.cvut.cz/psr/prednasky/3/03-rts.pdf>, slide 6: the scheduler selects a job with the earliest deadline.
