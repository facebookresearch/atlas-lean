# The critical instant theorem

Consider a finite, linearly ordered set of periodic tasks on one processor. Only these tasks run. Fix each task's positive integer run-time and period, and give it a fixed priority in a linearly ordered set. Each phase is an arbitrary nonnegative integer giving the first release time. Subsequent releases are one period apart. See [The Liu–Layland periodic task model](periodic-task-model/the-liu-layland-periodic-task-model.md) and [Fixed-priority rules](periodic-task-model/is-fixed-priority.md).

In each slot the processor runs the pending task with the smallest priority value, breaking ties by the smallest task index, and idles if none is pending (see [Preemptive priority-driven schedules](periodic-task-model/produce-schedule.md)). A request is pending from its release until completion or its deadline, whichever comes first. It must receive its run-time in slots by the next release of the same task. Otherwise it is dropped and has no response time. For a completed request the response time is the elapsed time from release to completion (see [Response time of a request](periodic-task-model/response-time.md)). A schedule is feasible if every request meets its deadline.

1. Suppose the schedule is feasible for every choice of phases. Whenever a request of a task is released together with a request of every task preceding it in the priority order, including the tie-break, its release is a *critical instant*: its response time exists and is at least that of every request of the same task under every choice of phases. For the first task in the order, the simultaneous-release condition is empty.
2. Independently, set all phases to zero. If the first request of every task meets its deadline in this schedule, then the schedule is feasible for every choice of phases.

With no tasks both statements hold vacuously. See [Feasibility examples for the critical instant theorem](fixed-priority-schedulability-tests/critical-instant-feasibility-examples.md) for the role of the phase and feasibility assumptions.

## Sources

- C. L. Liu and J. W. Layland, *Scheduling Algorithms for Multiprogramming in a Hard-Real-Time Environment*, reprint hosted by the University of Pennsylvania, §4, pp. 3–4: the definitions of response time and critical instant, Theorem 1 on simultaneous requests, and the following feasibility test. Journal edition: *Journal of the ACM* 20(1), 1973, pp. 46–61, §4, Theorem 1 and the following remark (not read; unverified).
- R. Bettati, [*Priority Driven Scheduling*](https://people.engr.tamu.edu/bettati/Courses/663/2016C/Slides/priority_driven.pdf), CPSC 663: Real-Time Systems, Texas A&M University, 2016, p. 12: the critical instant criterion with completion before the next release. The discrete slots, deadline drops, tie-break and explicit quantification over phases are conventions of the formulation here.
