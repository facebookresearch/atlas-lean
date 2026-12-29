# A deadline miss caused by release jitter

Consider two constrained-deadline sporadic tasks $\tau_1=(3,12,8)$ and $\tau_2=(6,20,10)$, with triples giving the execution-time bound, minimum interarrival time and relative deadline, in that order. Each job requires its full execution-time bound. A single unit-speed processor always runs the highest-priority released unfinished job, preempting immediately when necessary. Task $\tau_1$ has higher priority than $\tau_2$, and there is no resource blocking. No job arrives before time $0$. The first two jobs of $\tau_1$ arrive at times $0$ and $12$ and are released at times $4$ and $12$, respectively, with release jitter bounded by $4$. The first job of $\tau_2$ arrives and is released at time $4$, with zero release jitter. Then that job of $\tau_2$ is unfinished at its deadline, time $14$.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)
- [Bounded release jitter](bounded-release-jitter.md)

## Proof depends on

None.

## Sources

- N. Audsley, A. Burns, M. Richardson, K. Tindell and A. J. Wellings, "Applying new scheduling theory to static priority pre-emptive scheduling", Software Engineering Journal 8(5):284–292, 1993; author version: https://www.math.unipd.it/~tullio/RTS/2009/ABRTW-1993.pdf; Section 4, Table 2 and Figure 4 with its accompanying discussion.
