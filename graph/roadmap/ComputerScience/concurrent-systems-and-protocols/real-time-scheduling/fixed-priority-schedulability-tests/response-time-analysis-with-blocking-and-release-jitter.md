# Response-time analysis with blocking and release jitter

Consider [sporadic tasks](constrained-deadline-sporadic-tasks.md) $\tau_i = (C_i, T_i, D_i)$ with $D_i \le T_i$ scheduled by preemptive fixed priorities on one processor, where each job of $\tau_i$ is released at most $J_i$ after its arrival and is blocked by lower-priority jobs for at most $B_i$ in total (as under the [priority ceiling protocol](../resource-access-protocols/the-priority-ceiling-protocol.md), where $B_i$ is the longest critical section of a lower-priority task on a semaphore with ceiling at least the priority of $\tau_i$). Let $r_i$ be the least solution of

$$
r_i = C_i + B_i + \sum_{j \in hp(i)} \left\lceil \frac{r_i + J_j}{T_j} \right\rceil C_j ,
$$

if one exists; the iteration from $r_i^0 = 0$ reaches it, and may be stopped once an iterate exceeds $D_i - J_i$, since then no solution satisfies the test. If a solution exists and $J_i + r_i \le D_i$, then every job of $\tau_i$ completes within $J_i + r_i$ of its arrival, that is, within $r_i$ of its release.

## Depends on


- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)
- [Bounded release jitter](bounded-release-jitter.md)

## Proof depends on

- [Releases of a sporadic task in a window](releases-of-a-sporadic-task-in-a-window.md)

## Expansion

Two proof steps remain:

- Prove the general critical-instant claim with bounded release jitter: for the job of $\tau_i$ under study, it suffices to consider a job of each higher-priority task released simultaneously with it at the end of that higher-priority job's jitter window, followed by higher-priority jobs released without delay. The [two-task deadline-miss example](release-jitter-deadline-miss.md) shows how this arrangement can cause an extra preemption, but does not establish the general worst-case claim.
- Prove that under the priority ceiling protocol a job of $\tau_i$ can be blocked by lower-priority jobs at most once, and that this contributes at most $B_i$ to the busy period, where $B_i$ is the length of the longest lower-priority critical section on a semaphore with ceiling at least the priority of $\tau_i$.

## Sources

- N. Audsley, A. Burns, M. Richardson, K. Tindell and A. J. Wellings, "Applying new scheduling theory to static priority pre-emptive scheduling", *Software Engineering Journal* 8(5):284–292, 1993; author version <https://www.math.unipd.it/~tullio/RTS/2009/ABRTW-1993.pdf>, Section 3, equations (1)–(3) (blocking term and the iteration), and Section 4, equations (5)–(6) (release jitter).
