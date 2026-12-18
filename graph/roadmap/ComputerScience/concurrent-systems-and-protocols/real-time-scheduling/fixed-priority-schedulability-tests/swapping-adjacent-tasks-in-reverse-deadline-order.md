# Swapping adjacent tasks in reverse deadline order

Consider a finite set of independent sporadic tasks in discrete time. Each task $\tau_i$ has positive integer parameters: an execution bound $C_i$, a minimum release separation $T_i$ and a relative deadline $D_i \le T_i$. Jobs are ready at release and neither block nor suspend themselves. One processor runs the highest-priority ready task, with distinct fixed task priorities and cost-free preemption.

Suppose that every job meets its deadline for every allowed sequence of releases and execution times. Let tasks $A$ and $B$ be consecutive in decreasing priority order, with $A$ first but $D_A > D_B$.

Exchanging the priorities of $A$ and $B$ and leaving all others fixed preserves schedulability of the whole set. In particular, if $R_i$ and $R'_i$ denote the worst-case response times of task $i$ before and after the exchange, respectively, then $R'_A = R_B$ and $R'_B \le R_B$.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)

## Proof depends on

- [Exact response-time test for constrained-deadline sporadic tasks](exact-response-time-test-for-constrained-deadline-sporadic-tasks.md)

## Sources

- R. I. Davis, L. Cucu-Grosjean, M. Bertogna and A. Burns, [A review of priority assignment in real-time systems](https://www-users.cs.york.ac.uk/robdavis/papers/JSA2016Priority.pdf), *Journal of Systems Architecture* 65 (2016), author version, Sections II.A–B and IV, equation (1) and the inductive step in the proof of Theorem 1 (Figure 5): the strict inversion, both response-time comparisons and schedulability of the other tasks.
