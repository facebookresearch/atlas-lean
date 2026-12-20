# Critical instant for constrained-deadline sporadic tasks

Consider a finite set of independent sporadic tasks in discrete time. For each task $\tau_j$, the execution bound $C_j$, minimum release separation $T_j$ and relative deadline $D_j$ are positive integers with $D_j \le T_j$. Jobs are ready at release and do not block or suspend themselves. The tasks have distinct fixed priorities. One processor runs the highest-priority ready task, taking its jobs in release order and preempting at no cost.

Fix a task $\tau_i$. Start with no pending jobs and release a job of $\tau_i$ and one of every higher-priority task at time $0$. Each higher-priority task $\tau_j$ then releases jobs every $T_j$ time units. Give each of these jobs, including the first job of $\tau_i$, its full execution bound.

All jobs of $\tau_i$ meet their deadlines for every allowed sequence of releases and execution times if and only if this first job of $\tau_i$ completes by time $D_i$. In that case the time it takes from release to completion is the largest possible response time of a job of $\tau_i$.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)

## Proof depends on

- [Releases of a sporadic task in a window](releases-of-a-sporadic-task-in-a-window.md): the bound on higher-priority work released in a window that starts with no earlier higher-priority job pending.

## Sources

- R. I. Davis, L. Cucu-Grosjean, M. Bertogna and A. Burns, [A review of priority assignment in real-time systems](https://www-users.cs.york.ac.uk/robdavis/papers/JSA2016Priority.pdf), *Journal of Systems Architecture* 65 (2016), author version, Sections II.A–B and IV, opening paragraphs through equation (1) and its stopping conditions: discrete time, the simultaneous releases, interference at minimum separations and the deadline test.
- P. Ekberg and W. Yi, [Fixed-Priority Schedulability of Sporadic Tasks on Uniprocessors is NP-hard](https://user.it.uu.se/~ponek616/files/RTSS17/RTSS17.pdf), *IEEE Real-Time Systems Symposium* (2017), author version, Section I.A and Section I.B, Theorem I.4: preemption, order within a task and the response-time criterion.
