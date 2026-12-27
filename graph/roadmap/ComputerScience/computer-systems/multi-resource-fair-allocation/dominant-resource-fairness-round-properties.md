# Round properties of dominant resource fairness

Consider the [dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md) for a finite set $N$ of $n$ agents with decidable equality and a finite set $R$ of divisible resources. Each agent $i$ reports nonnegative real [task demands](leontief-multi-resource-allocation-model.md) $D_{ir}$, positive for at least one resource. Write $d_{ir}=D_{ir}/\max_{q\in R}D_{iq}$ for the normalized demands and $A_i=(A_{ir})_{r\in R}$ for the fractions of the resources allocated to $i$.

In round $t\ge 1$, let $S_t$ be the active set, $s_{rt}$ the surplus of resource $r$ at the start of the round and $\theta_t$ the common increment in the active agents' dominant shares. Then:

1. Whenever $S_t\ne\varnothing$, $\theta_t>0$, some resource $r$ with $\sum_{i\in S_t}d_{ir}>0$ is saturated ($s_{r,t+1}=0$), and $S_{t+1}$ is a proper subset of $S_t$.
2. No agent is active in round $n+1$.
3. For each agent $i$ there is a dominant share $y_i\ge 0$ such that $A_{ir}=y_i d_{ir}$ for every $r$ and $u_i(A_i)=y_i$. Here the utility $u_i(A_i)$ is the supremum of the real numbers $z\ge 0$ satisfying $z d_{ir}\le A_{ir}$ for every $r\in R$.

If $N$ is empty the active set is empty from the start and there are no agents to quantify over. If $R$ is empty the demand condition requires $N$ to be empty.

## Remarks

The source's claims beyond the statement above.

*Example (zero demands).* With normalized demands $\langle 1, 0\rangle$ for agent 1 and $\langle 0, 1\rangle$ for agents 2 and 3, round 1 has $\theta_1 = 1/2$: every agent's dominant share rises to $1/2$, so agent 1 receives half of resource 1 and agents 2 and 3 receive half of resource 2 each. Resource 2 is then saturated and agents 2 and 3 are frozen, while agent 1 stays active with a surplus of $1/2$ on resource 1. Round 2 has $\theta_2 = 1/2$ and gives agent 1 the remaining half of resource 1. In the final allocation agent 1 holds all of resource 1 (dominant share 1) and agents 2 and 3 hold half of resource 2 each (dominant share $1/2$). With demands $\langle 1, \epsilon\rangle$ for agent 1 and $\langle \epsilon, 1\rangle$ for agents 2 and 3 instead, where $0 < \epsilon < 1$, all demands are positive, $\max_r \sum_i d_{ir} = 2 + \epsilon$, and a single round gives every agent dominant share $1/(2+\epsilon)$: agent 1 receives only $1/(2+\epsilon)$ of resource 1, about half for small $\epsilon$. Dominant shares need not be equal once some demands are zero. (Parkes, Procaccia and Shah, Section 3, pp. 3:7–3:8)

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version (page numbers 3:1–3:22 as printed there). Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example (pp. 3:4–3:5); Section 3, the zero-demand example, including the second round in which agent 1 receives the unallocated half of resource 1, and Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) (pp. 3:7–3:8).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task, under the stated assumptions), Appendix A.1 (progressive filling); evaluation sections are empirical.
