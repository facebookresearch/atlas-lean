# Shortest remaining processing time minimizes total flow time

For finitely many jobs $J_1, \dots, J_n$ on a single machine, with release times $r_j \ge 0$ and processing times $p_j \ge 0$, and with preemption allowed, consider the [preemptive schedules](../../concurrent-systems-and-protocols/real-time-scheduling/deadline-driven-scheduling/preemptive-schedules-of-jobs-on-one-processor.md) of these jobs, in which a job never runs before its release, and the completion time $C_j$ of each job, the first time at or after $r_j$ by which the job has received its processing time $p_j$ (the processing time is the job's execution requirement; deadlines play no role here). In particular a job with $p_j = 0$ completes at its release. The shortest-remaining-processing-time rule, which runs a released unfinished job with the least remaining processing time whenever there is a released unfinished job and otherwise idles, minimizes the total flow time $\sum_j (C_j - r_j)$ among the schedules in which every job completes. Since $\sum_j r_j$ does not depend on the schedule, this is the same as minimizing the total completion time $\sum_j C_j$.

## Depends on

- [Preemptive schedules of jobs on one processor](../../concurrent-systems-and-protocols/real-time-scheduling/deadline-driven-scheduling/preemptive-schedules-of-jobs-on-one-processor.md)

## Sources

- C. Stein (instructor) and N. Mohan (scribe), "Lecture 8: Sum of completion times with release dates", IEOR 8100 Scheduling Algorithms lecture notes, Columbia University, 2016, Section 3, the optimality of shortest remaining processing time for $1 \mid \mathrm{pmtn}, r_j \mid \sum_j C_j$, <https://www1.columbia.edu/~cs2035/courses/ieor8100.F16/lec8.pdf>
- L. Schrage, "A proof of the optimality of the shortest remaining processing time discipline", *Operations Research* 16(3):687–690, 1968
