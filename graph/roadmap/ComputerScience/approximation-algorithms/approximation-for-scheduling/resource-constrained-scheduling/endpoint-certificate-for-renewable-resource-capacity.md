# Event-time checks for resource feasibility

Consider finitely many nonpreemptive activities $i$ with start times $S_i$ and durations $p_i \ge 0$. Activity $i$ is in process at time $t$ when $S_i \le t < S_i + p_i$, so it occupies the half-open interval $[S_i, S_i + p_i)$ and an activity of zero duration occupies no time. There are renewable resources $k$, each with a constant availability $B_k \ge 0$, and activity $i$ uses $b_{ik} \ge 0$ units of resource $k$ in every time period in which it is in process. With $A_t = \{ i : S_i \le t < S_i + p_i \}$ the set of activities in process at time $t$, the *load* of resource $k$ at time $t$ is $D_k(t) = \sum_{i \in A_t} b_{ik}$, and the schedule satisfies the *resource constraints* when $D_k(t) \le B_k$ for every resource $k$ and every time $t$.

The *event times* are the finitely many start times $S_i$ and completion times $S_i + p_i$. The load $D_k(t)$ is constant on each interval between consecutive distinct event times, and it is zero before the first and after the last event. Hence $D_k(t) \le B_k$ for every real $t$ if and only if $D_k(e) \le B_k$ at every event time $e$, for each resource $k$: checking the finitely many event times is a complete certificate of resource feasibility. Here $D_k(e)$ counts the activities in process at $e$, those of positive duration that start at $e$ and those already running, and none that complete at $e$, so it is the demand immediately after the event $e$.

## Depends on

- [Active set and renewable resource load](active-set-and-renewable-resource-load.md), with the start included and the completion excluded.
- The finite set of start and completion times and a constant nonnegative real capacity for each resource.

## Proof depends on

- [Active sets change only at event times](active-sets-change-only-at-event-times.md)
- Every nonempty finite set of real numbers has a greatest element.
- Finite sums over equal active sets agree, and a sum over an empty set is zero.

## Expansion

The comparison of a time with the last event time at or before it, and the times before the first and after the last event, have a page, listed above. It includes coincident starts and finishes, zero durations and the empty schedule. It remains to look for the equivalence, for real times, in the literature on scheduling.

## Sources

- O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version hosted by Marcel Mongeau (separate pagination), §1.1, pp. 3–4, (2), for the half-open active set and capacity constraint on the integer horizon.
- O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for resource-constrained project scheduling problems*, *Computers & Operations Research* 38(1) (2011), 3–13, DOI 10.1016/j.cor.2009.12.011 (not read; unverified).
- The real-time conventions and the endpoint equivalence are those of the original problem. The equivalence is derived here, not attributed to the paper.
