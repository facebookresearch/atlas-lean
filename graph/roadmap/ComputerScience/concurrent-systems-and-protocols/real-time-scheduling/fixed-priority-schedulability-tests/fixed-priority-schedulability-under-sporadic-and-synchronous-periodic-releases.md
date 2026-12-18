# Fixed-priority schedulability under sporadic and synchronous periodic releases

Fix a total priority order on a finite set of independent tasks. Task $\tau_i$ has positive integer parameters $C_i$, $D_i$ and $T_i$. A job of $\tau_i$ needs at most $C_i$ units of execution and has its deadline $D_i$ time units after release. There is no restriction on $D_i$ relative to $T_i$.

A released job is ready until it finishes. One processor always serves the highest-priority task with a ready job, taking jobs of that task in order of release. Preemption takes no time. For a given release rule, schedulability means meeting every deadline for all allowed release sequences and execution times.

The following two conditions are equivalent for the same task parameters and priority order (for an empty set both conditions are vacuous):

- The set is schedulable with sporadic releases, where successive jobs of $\tau_i$ are released at least $T_i$ time units apart.
- The set is schedulable with synchronous periodic releases, where all tasks first release together and each $\tau_i$ releases a job every $T_i$ time units thereafter.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md): the sporadic and periodic release rules, without the optional deadline constraint.

## Sources

- P. Ekberg and W. Yi, [Fixed-Priority Schedulability of Sporadic Tasks on Uniprocessors is NP-hard](https://user.it.uu.se/~ponek616/files/RTSS17/RTSS17.pdf), *IEEE Real-Time Systems Symposium* (2017), author version, Section I.A, definitions and Theorem I.1(i).
