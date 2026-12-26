# Dominant resource fairness with positive demands

Let $N$ be a nonempty finite set of agents with decidable equality and $R$ a finite set of divisible resources. Each agent $i$ reports nonnegative real [task demands](leontief-multi-resource-allocation-model.md) $D_{ir}$, positive for at least one resource, so $R$ is nonempty. Suppose the normalized demands $d_{ir}=D_{ir}/\max_{q\in R}D_{iq}$ are strictly positive for all $i,r$.

The [dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md) gives every agent the same dominant share

$$x = \frac{1}{\max_{r \in R} \sum_{i \in N} d_{ir}},$$

the largest real $x$ with $\sum_{i\in N} x\,d_{ir}\le 1$ for every $r$. It allocates the fraction $A_{ir}=x\,d_{ir}$ of each resource $r$ to each agent $i$. The utility $u_i(A_i)$ of the bundle $A_i=(A_{ir})_{r\in R}$, the supremum of the real numbers $z\ge 0$ satisfying $z d_{ir}\le A_{ir}$ for all $r\in R$, equals $x$.

## Remarks

The source's claims beyond the statement above.

*Example.* For 9 CPUs and 18 GB with tasks $\langle 1 \text{ CPU}, 4 \text{ GB}\rangle$ and $\langle 3 \text{ CPU}, 1 \text{ GB}\rangle$, $d_1 = \langle 1/2, 1\rangle$ and $d_2 = \langle 1, 1/6\rangle$, and $x = 2/3$: agent 1 gets 1/3 of the CPUs and 2/3 of the memory (3 CPUs, 12 GB: three tasks) and agent 2 gets 2/3 of the CPUs and 1/9 of the memory (6 CPUs, 2 GB: two tasks). Both dominant shares equal 2/3. (Parkes, Procaccia and Shah, Section 2.1, pp. 3:4–3:5; Ghodsi et al., Section 4.1)

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version (page numbers 3:1–3:22 as printed there). Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example (pp. 3:4–3:5); Section 3, the zero-demand example, including the second round in which agent 1 receives the unallocated half of resource 1, and Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) (pp. 3:7–3:8).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task, under the stated assumptions), Appendix A.1 (progressive filling); evaluation sections are empirical.
