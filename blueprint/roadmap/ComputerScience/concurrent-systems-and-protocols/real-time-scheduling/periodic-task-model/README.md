# The Liu–Layland periodic task model

In the discrete-time Liu–Layland model, a finite set of independent periodic tasks shares one processor. Each task has a positive integer run time $C$, a positive integer period $T$ and a nonnegative integer phase $\varphi$; $C$ may exceed $T$. Its request $k = 0, 1, 2, \ldots$ is released at $\varphi + kT$ and is due at the next release, $\varphi + (k+1)T$. A schedule runs at most one task in each slot $[t,t+1)$, for $t \in \mathbb{N}$, and may idle. A request is fulfilled if its task runs in at least $C$ slots in its release-to-deadline interval $[\varphi + kT, \varphi + (k+1)T)$. An overflow occurs at the deadline of an unfulfilled request. A schedule is feasible for the given task set and phases if every request is fulfilled, so that no overflow occurs. Non-periodic routines are outside this model.

## Idea

Releases fix each request's deadline, regardless of how the processor is scheduled. Preemption can split a request's work across several slots; only the slots in that request's own window count. Feasibility tests whether all those windows receive enough work. Priority rules are ways to choose a schedule, not part of the definition of feasibility.

## Statements

- [The Liu–Layland periodic task model](the-liu-layland-periodic-task-model.md)
- [Periodic tasks](periodic-task.md), the release pattern for one task.
- [Work received by a request](received-work.md)
- [Pending requests](is-live.md)
- [The first overflow of a schedule](first-overflow.md)
- [Response time of a request](response-time.md)
- [Fixed-priority rules](is-fixed-priority.md)
- [The deadline-driven priority rule](deadline-rule.md)
- [Preemptive priority-driven schedules](produce-schedule.md)
- [Processor utilization of a task set](utilization.md)
- [Hyperperiod of a task set](hyperperiod.md)
- [Feasibility needs every run-time to be at most its period](run-time-le-period.md)
- [Feasibility of a single periodic task](feasible-produce-schedule-iff-of-unique.md), the exact test for one task under a priority-driven schedule.
