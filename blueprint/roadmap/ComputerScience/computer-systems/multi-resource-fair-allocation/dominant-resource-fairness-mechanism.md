# Dominant resource fairness mechanism

Dominant resource fairness (DRF) applies max-min fairness to dominant shares: it raises every agent's dominant share at the same rate, with resources in proportion to demands, freezing agents whose resources run out.

**Positive demands.** In the Leontief multi-resource allocation model, if every agent demands every resource ($d_{ir} > 0$ for all $i, r$), DRF gives every agent the same dominant share

$$x = \frac{1}{\max_{r \in R} \sum_{i \in N} d_{ir}},$$

the largest $x$ with $\sum_i x\, d_{ir} \le 1$ for all $r$, and allocates $A_{ir} = x\, d_{ir}$.

**General demands (progressive filling in rounds).** Start with surplus $s_{r1} = 1$ for every resource and active set $S_1 = N$. In round $t$, while $S_t \neq \varnothing$:

$$\theta_t = \min_{r \,:\, \sum_{i \in S_t} d_{ir} > 0} \frac{s_{rt}}{\sum_{i \in S_t} d_{ir}}, \qquad A_{irt} = \theta_t\, d_{ir}\ (i \in S_t),$$

subtract the allocated amounts from the surpluses, and let $S_{t+1}$ be the agents of $S_t$ all of whose demanded resources ($d_{ir} > 0$) still have positive surplus. DRF allocates $A_{ir} = \sum_t A_{irt}$. Each round increases the dominant shares of all active agents equally until at least one resource is saturated; the agents that use a saturated resource are frozen.

*Example.* For 9 CPUs and 18 GB with tasks $\langle 1 \text{ CPU}, 4 \text{ GB}\rangle$ and $\langle 3 \text{ CPU}, 1 \text{ GB}\rangle$, $d_1 = \langle 1/2, 1\rangle$ and $d_2 = \langle 1, 1/6\rangle$, so $x = 1/\max(3/2, 7/6) = 2/3$: agent 1 gets 1/3 of the CPUs and 2/3 of the memory (3 CPUs, 12 GB: three tasks) and agent 2 gets 2/3 of the CPUs and 1/9 of the memory (6 CPUs, 2 GB: two tasks). Both dominant shares equal 2/3.

*Example (zero demands).* With normalized demands $\langle 1, 0\rangle$ for agent 1 and $\langle 0, 1\rangle$ for agents 2 and 3, round 1 gives agent 1 all of resource 1 and agents 2 and 3 half of resource 2 each; with $\langle 1, \epsilon\rangle$ and $\langle \epsilon, 1\rangle$ instead, agent 1 receives only about half of resource 1. So dominant shares need not be equal once some demands are zero.

*Boundaries.* DRF is defined for divisible resources and tasks. A cluster scheduler implements it approximately, by repeatedly launching a task of the user with the lowest dominant share while the task fits; with indivisible tasks on several machines, allocations then differ from the continuous ones by about one maximal task. Weighted versions scale demands by agents' contributions. The throughput and fairness improvements measured in a cluster manager are empirical results, not consequences of the definition.

## Depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

None.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), 22 pp., doi:[10.1145/2739040](https://doi.org/10.1145/2739040), Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example; Section 3, Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) and the zero-demand example preceding it.
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, [source text](https://www.usenix.org/conference/nsdi11/dominant-resource-fairness-fair-allocation-multiple-resource-types), Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task), Appendix A.1 (progressive filling); evaluation sections are empirical.
