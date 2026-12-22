# Event-time checks for resource feasibility

Consider finitely many nonpreemptive activities $i$ with start times $S_i$ and durations $p_i \ge 0$. Activity $i$ is in process at time $t$ when $S_i \le t < S_i + p_i$, so it occupies the half-open interval $[S_i, S_i + p_i)$ and an activity of zero duration occupies no time. There are renewable resources $k$, each with a constant availability $B_k \ge 0$, and activity $i$ uses $b_{ik} \ge 0$ units of resource $k$ in every time period in which it is in process. With $A_t = \{ i : S_i \le t < S_i + p_i \}$ the set of activities in process at time $t$, the *load* of resource $k$ at time $t$ is $D_k(t) = \sum_{i \in A_t} b_{ik}$, and the schedule satisfies the *resource constraints* when $D_k(t) \le B_k$ for every resource $k$ and every time $t$.

The *event times* are the finitely many start times $S_i$ and completion times $S_i + p_i$. The load $D_k(t)$ is constant on each interval between consecutive distinct event times, and it is zero before the first and after the last event. Hence $D_k(t) \le B_k$ for every real $t$ if and only if $D_k(e) \le B_k$ at every event time $e$, for each resource $k$: checking the finitely many event times is a complete certificate of resource feasibility. Here $D_k(e)$ counts the activities in process at $e$, those of positive duration that start at $e$ and those already running, and none that complete at $e$, so it is the demand immediately after the event $e$.

## Proof

An activity enters or leaves $A_t$ only at one of its two endpoints, and $A_t$ contains the activity $i$ on the half-open interval $[S_i, S_i + p_i)$, which is closed on its left end. So $A_t = A_e$ for every $t$ in $[e, e')$, where $e < e'$ are consecutive event times; for $t$ before the first event $A_t$ is empty, and for $t$ at or after the last event $A_t$ is empty, so that the load is $0 \le B_k$ there. Every real $t$ therefore has the same load as an event time or has load zero.

## Expansion

This page becomes ready once:

- The equivalence of the resource constraints at every real time with the event-time check is settled, by a source that states it (the cited paper states the constraints and the event-based demand bound, not their equivalence) or by a Lean proof.

## Sources

- O. Koné, C. Artigues, P. Lopez and M. Mongeau, "Event-based MILP models for resource-constrained project scheduling problems", *Computers & Operations Research* 38(1):3–13, 2011, <https://doi.org/10.1016/j.cor.2009.12.011>: Section 1.1 (the set $A_t$ of activities in process at time $t$, taken half-open, and the resource constraints over the integer horizon, with integer availabilities and per-period demands) and Section 3.1, constraints (33)–(34) (the demand of resource $k$ immediately after each event $e$ is bounded by the availability), with events the start and end times of activities. Nonnegative demands and availabilities, real times and the equivalence are the conventions and the claim of this page.
