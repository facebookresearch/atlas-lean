# Deadline-monotonic optimality for sporadic and synchronous periodic tasks

Consider a finite set of independent tasks in discrete time. Task $\tau_i$ has positive integer parameters $C_i$, $T_i$ and $D_i$, with $D_i \le T_i$. Each job released at time $s$ needs at most $C_i$ units of execution and must finish by $s+D_i$. Use one of the following release rules for the whole set:

- Sporadic: successive releases of $\tau_i$ are at least $T_i$ units apart.
- Synchronous periodic: the releases of $\tau_i$ occur at $kT_i$ for integers $k \ge 0$.

Jobs are ready at release and do not block or suspend themselves. A fixed priority assignment totally orders the tasks. One processor runs the oldest unfinished job of the highest-ranked task with work ready, preempting at no cost. An assignment is schedulable if all deadlines are met for every release sequence allowed by the chosen rule and every choice of execution times within the bounds. This condition is vacuous for the empty task set.

If some fixed priority assignment is schedulable, then every deadline-monotonic assignment is schedulable: a smaller relative deadline gives higher priority, and tasks with equal relative deadlines may be put in any fixed order.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)

## Proof depends on

- [Swapping adjacent tasks in reverse deadline order](swapping-adjacent-tasks-in-reverse-deadline-order.md): the strict inversions in the sporadic case.
- [Exact response-time test for constrained-deadline sporadic tasks](exact-response-time-test-for-constrained-deadline-sporadic-tasks.md): exchanging adjacent tasks with equal relative deadlines, which reaches every order of ties.
- [Fixed-priority schedulability under sporadic and synchronous periodic releases](fixed-priority-schedulability-under-sporadic-and-synchronous-periodic-releases.md): the passage between release rules in Ekberg and Yi, Section I.A.

## Remarks

The source's claims beyond the statement above. For implicit deadlines ($D_i=T_i$), the priority order is rate-monotonic (Ekberg and Yi, Section I.B after Theorem I.2). See also [Optimality of rate-monotonic priorities](../optimality-of-rate-monotonic-priorities.md). Deadline-monotonic optimality need not hold for periodic tasks with fixed release offsets, or for synchronous periodic tasks if deadlines may exceed periods (Davis et al., Section III, Figures 2 and 3, respectively).

## Sources

- P. Ekberg and W. Yi, [Fixed-Priority Schedulability of Sporadic Tasks on Uniprocessors is NP-hard](https://user.it.uu.se/~ponek616/files/RTSS17/RTSS17.pdf), *IEEE Real-Time Systems Symposium* (2017), author version, Section I.A including Theorem I.1(i) and the paragraph following it, and Section I.B through Theorem I.2 and the following paragraph: both release rules, schedulability, arbitrary tie-breaking and the implicit-deadline case.
- R. I. Davis, L. Cucu-Grosjean, M. Bertogna and A. Burns, [A review of priority assignment in real-time systems](https://www-users.cs.york.ac.uk/robdavis/papers/JSA2016Priority.pdf), *Journal of Systems Architecture* 65 (2016), author version, Sections II.A–C, III (Tables I–II and Figures 2–3) and IV (Theorem 1): discrete time, zero offsets for synchronous tasks, limits of optimality and the sporadic proof.
- R. I. Davis and A. Burns, [A survey of hard real-time scheduling for multiprocessor systems](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf), *ACM Computing Surveys* 43(4), article 35 (2011), author version, Sections 2.2 and 5: task parameters, both cases of uniprocessor optimality and the two exceptions.
- The attribution in Davis and Burns, Section 5, and Ekberg and Yi, Theorem I.2, is to J. Y.-T. Leung and J. Whitehead, [On the complexity of fixed-priority scheduling of periodic, real-time tasks](https://doi.org/10.1016/0166-5316(82)90024-4), *Performance Evaluation* 2(4):237–250, 1982 (not read; unverified).
