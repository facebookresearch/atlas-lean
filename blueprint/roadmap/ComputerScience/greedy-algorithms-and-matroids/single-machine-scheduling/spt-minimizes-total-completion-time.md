# Shortest processing time first minimizes total completion time

Let finitely many jobs have real processing times $p_j\ge 0$, all released at time $0$. A feasible nonpreemptive schedule on one machine runs every job exactly once. In its order $(j_1,\ldots,j_n)$, the first start time is nonnegative, and each subsequent start time is at least the preceding job's completion time. Write $C_j$ for the end of job $j$'s run. Running the jobs from time $0$ without idle time in any order of nondecreasing $p_j$ minimizes $\sum_j C_j$ over all such schedules. Jobs with equal processing times may be ordered arbitrarily.

## Depends on

- [Single-machine schedule](is-schedule.md)
- [Completion time on a single machine](completion-time.md)
- [Total weighted completion time](total-weighted-completion-time.md)

## Proof depends on

- [Adjacent interchange for total completion time](adjacent-interchange-for-total-completion-time.md)

## Proof sketch

In a fixed job order, the idle-free completion time of each job equals the sum of the processing times up to and including it. In any feasible execution in that order, each completion time is at least that prefix sum, since the first start time and every intervening gap are nonnegative. Removing idle time therefore preserves feasibility and does not increase the objective.

In an idle-free order, exchange any adjacent pair with $p_a>p_b$ and $a$ before $b$. The objective decreases by $p_a-p_b$. The number of pairs in strict decreasing order of processing time falls by exactly one per exchange: the exchanged pair is no longer inverted and its order relative to all other jobs is unchanged. Eventually there is no adjacent inversion, so the processing times are nondecreasing. All such orders have the same numerical processing-time sequence, hence the same sum of completion times.

## Related result

- [Smith's rule minimizes total weighted completion time](../smith-s-rule-for-weighted-completion-time.md): for idle-free schedules, its order and objective specialize to the unweighted problem when $w_j=1$ for every job.

## Sources

- C. Stein (instructor) and N. Mohan (scribe), "Lecture 8: Sum of completion times with release dates", IEOR 8100 Scheduling Algorithms lecture notes, Columbia University, 2016, Section 1, the optimality of shortest processing time first for $1 \| \sum_j C_j$, <https://www1.columbia.edu/~cs2035/courses/ieor8100.F16/lec8.pdf>
- W. E. Smith, "Various optimizers for single-stage production", *Naval Research Logistics Quarterly* 3(1–2):59–66, 1956
- M. L. Pinedo, *Scheduling: Theory, Algorithms, and Systems*, 5th ed., Springer, 2016
- N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds, 2004/2005, Handout 2, "Single machine problems", Section 1 and Theorem 1, pp. 1–3, <https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf>.
