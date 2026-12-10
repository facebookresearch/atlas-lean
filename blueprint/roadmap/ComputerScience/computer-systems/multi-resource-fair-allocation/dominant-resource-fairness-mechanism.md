# Dominant resource fairness mechanism

Dominant resource fairness (DRF) applies max-min fairness to dominant shares: it raises every agent's dominant share at the same rate, with resources in proportion to demands, freezing agents whose resources run out.

**Positive demands.** In the Leontief multi-resource allocation model, if every agent demands every resource ($d_{ir} > 0$ for all $i, r$), DRF gives every agent the same dominant share

$$x = \frac{1}{\max_{r \in R} \sum_{i \in N} d_{ir}},$$

the largest $x$ with $\sum_i x\, d_{ir} \le 1$ for all $r$, and allocates $A_{ir} = x\, d_{ir}$.

**General demands (progressive filling in rounds).** Start with surplus $s_{r1} = 1$ for every resource and active set $S_1 = N$. In round $t$, while $S_t \neq \varnothing$:

$$\theta_t = \min_{r \,:\, \sum_{i \in S_t} d_{ir} > 0} \frac{s_{rt}}{\sum_{i \in S_t} d_{ir}}, \qquad A_{irt} = \theta_t\, d_{ir}\ (i \in S_t),$$

subtract the allocated amounts from the surpluses, and let $S_{t+1}$ be the agents of $S_t$ all of whose demanded resources ($d_{ir} > 0$) still have positive surplus. DRF allocates $A_{ir} = \sum_t A_{irt}$. Each round increases the dominant shares of all active agents equally until at least one resource is saturated; the agents that use a saturated resource are frozen.

*Example.* For 9 CPUs and 18 GB with tasks $\langle 1 \text{ CPU}, 4 \text{ GB}\rangle$ and $\langle 3 \text{ CPU}, 1 \text{ GB}\rangle$, $d_1 = \langle 1/2, 1\rangle$ and $d_2 = \langle 1, 1/6\rangle$, so $x = 1/\max(3/2, 7/6) = 2/3$: agent 1 gets 1/3 of the CPUs and 2/3 of the memory (3 CPUs, 12 GB: three tasks) and agent 2 gets 2/3 of the CPUs and 1/9 of the memory (6 CPUs, 2 GB: two tasks). Both dominant shares equal 2/3.

*Example (zero demands).* With normalized demands $\langle 1, 0\rangle$ for agent 1 and $\langle 0, 1\rangle$ for agents 2 and 3, round 1 has $\theta_1 = \min(1/1,\ 1/2) = 1/2$: every agent's dominant share rises to $1/2$, so agent 1 receives half of resource 1 and agents 2 and 3 receive half of resource 2 each. Resource 2 is then saturated and agents 2 and 3 are frozen, while agent 1 stays active because its only demanded resource still has surplus $1/2$. Round 2 has $\theta_2 = 1/2$ and gives agent 1 the remaining half of resource 1. In the final allocation agent 1 holds all of resource 1 (dominant share 1) and agents 2 and 3 hold half of resource 2 each (dominant share $1/2$). With demands $\langle 1, \epsilon\rangle$ for agent 1 and $\langle \epsilon, 1\rangle$ for agents 2 and 3 instead, where $0 < \epsilon < 1$, all demands are positive, $\max_r \sum_i d_{ir} = 2 + \epsilon$, and a single round gives every agent dominant share $1/(2+\epsilon)$: agent 1 receives only $1/(2+\epsilon)$ of resource 1, about half. So dominant shares need not be equal once some demands are zero.

*Boundaries.* DRF is defined for divisible resources and tasks. A cluster scheduler implements it approximately, by repeatedly launching a task of the user with the lowest dominant share while the task fits. For indivisible tasks, Ghodsi et al. (Section 6.2, Theorem 7) consider a cluster of $K$ machines and assume that every user's demands are strictly positive and that every machine holds at least the *max-task* $\langle \max_i D_{i1}, \dots, \max_i D_{im} \rangle$, the componentwise maximum of the users' task demand vectors, so that any task fits on any machine. Their procedure fills one machine at a time, each time giving a task to the user with the lowest dominant share, and moves to the next machine once less than a max-task remains free on the current one. When it ends, the users' allocations of their dominant resources differ from those of the continuous allocation by at most one max-task, in the sense that no user is ahead of another by more than one max-task relative to the continuous allocation.

## Depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

None.

## Expansion

*(derived, not stated in the source)*

Ghodsi et al. state their Theorem 7 informally, and its bound is for their procedure under these hypotheses only. Weighted versions scale demands by agents' contributions. The throughput and fairness improvements measured in a cluster manager are empirical results, not consequences of the definition.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version: <https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf> (page numbers 3:1–3:22 as printed there). Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example (pp. 3:4–3:5); Section 3, the zero-demand example, including the second round in which agent 1 receives the unallocated half of resource 1, and Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) (pp. 3:7–3:8).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy: <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf> (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task, under the stated assumptions), Appendix A.1 (progressive filling); evaluation sections are empirical.
