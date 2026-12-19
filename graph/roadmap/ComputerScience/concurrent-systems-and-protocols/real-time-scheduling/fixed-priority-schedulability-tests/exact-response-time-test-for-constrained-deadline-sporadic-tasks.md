# Exact response-time test for constrained-deadline sporadic tasks

Fix a total priority order on a finite set of independent sporadic tasks. Time is discrete and there is one processor, with cost-free preemption, no blocking and no release jitter. At each step the highest-priority task with a released but unfinished job runs its oldest such job. Tasks do not suspend themselves. For each task $\tau_j$, the execution bound $C_j$, minimum release separation $T_j$ and relative deadline $D_j$ are positive integers with $D_j \le T_j$.

For a task $\tau_i$, let $H_i$ consist of the indices of tasks ranked above it. Every job of $\tau_i$ finishes by its deadline for every allowed sequence of releases and execution times if and only if there is a solution $r$ with $0 < r \le D_i$ to

$$
r = C_i + \sum_{j \in H_i} \left\lceil \frac{r}{T_j} \right\rceil C_j .
$$

In that case the worst-case response time of $\tau_i$ is the least positive solution. The sum is zero if $H_i$ is empty.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)

## Proof depends on

- [Critical instant for constrained-deadline sporadic tasks](critical-instant-for-constrained-deadline-sporadic-tasks.md)
- [Releases of a sporadic task in a window](releases-of-a-sporadic-task-in-a-window.md): the release count without jitter, with no earlier jobs pending at the start of the window.

## Sources

- P. Ekberg and W. Yi, [Fixed-Priority Schedulability of Sporadic Tasks on Uniprocessors is NP-hard](https://user.it.uu.se/~ponek616/files/RTSS17/RTSS17.pdf), *IEEE Real-Time Systems Symposium* (2017), author version, Sections I.A–B, Theorem I.4 and equations (4)–(5): scheduling rule, least positive fixed point and deadline comparison.
- R. I. Davis, L. Cucu-Grosjean, M. Bertogna and A. Burns, [A review of priority assignment in real-time systems](https://www-users.cs.york.ac.uk/robdavis/papers/JSA2016Priority.pdf), *Journal of Systems Architecture* 65 (2016), author version, Sections II.A–B and IV, equation (1) and surrounding text: discrete time, synchronous releases and the contribution from higher priorities.
