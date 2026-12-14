# Dominant resource fairness mechanism

Dominant resource fairness (DRF) raises the dominant shares of all active agents at the same rate, with resources in proportion to demands, freezing agents whose resources run out.

In the [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md), with finitely many agents $N$, $|N| = n$, finitely many resources $R$ and normalized demands $d_{ir}$, DRF allocates in rounds $t = 1, \dots, n$. Start with surplus $s_{r1} = 1$ for every resource and active set $S_1 = N$. In round $t$, let

$$\theta_t = \min_{r \,:\, \sum_{i \in S_t} d_{ir} > 0} \frac{s_{rt}}{\sum_{i \in S_t} d_{ir}},$$

or $\theta_t = 0$ when no resource has $\sum_{i \in S_t} d_{ir} > 0$; every active agent $i \in S_t$ receives the fraction $A_{irt} = \theta_t\, d_{ir}$ of every resource $r$, and every other agent nothing; the surpluses become $s_{r,t+1} = s_{rt} - \sum_{i \in S_t} A_{irt}$; and $S_{t+1}$ is the set of agents of $S_t$ all of whose demanded resources ($d_{ir} > 0$) keep a positive surplus $s_{r,t+1}$. DRF gives agent $i$ the fraction $A_{ir} = \sum_{t=1}^{n} A_{irt}$ of resource $r$.

## Remarks

[Dominant resource fairness is Pareto optimal, envy-free and strategyproof](dominant-resource-fairness-is-pareto-optimal-envy-free-and-strategyproof.md) states, among other properties, that when all demands are strictly positive all agents receive the same dominant share $1/\max_{r} \sum_{i} d_{ir}$.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version: <https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf> (page numbers 3:1–3:22 as printed there). Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example (pp. 3:4–3:5); Section 3, the zero-demand example, including the second round in which agent 1 receives the unallocated half of resource 1, and Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) (pp. 3:7–3:8). The definition above is ExtendedDRF with all weights equal, which the source states with rounds repeated while some agent is active; the cap of $n$ rounds is introduced here.
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy: <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf> (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task, under the stated assumptions), Appendix A.1 (progressive filling); evaluation sections are empirical.
