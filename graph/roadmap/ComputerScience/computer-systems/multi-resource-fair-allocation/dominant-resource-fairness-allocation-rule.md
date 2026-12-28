# Dominant resource fairness mechanism

Dominant resource fairness (DRF) allocates divisible resources in rounds. In each round every active agent receives the same multiple of its normalized demands.

Let $N$ be a finite set of $n$ agents with decidable equality and $R$ a finite set of resources, each of total amount $1$. For the reported [Leontief task demands](leontief-multi-resource-allocation-model.md), $D_{ir}\ge 0$ is the real fraction of resource $r$ needed for one divisible task of agent $i$. Each agent needs a positive amount of some resource. Write $d_{ir}=D_{ir}/\max_{q\in R}D_{iq}$ for the normalized demands. A dominant resource of $i$ is one with $d_{ir}=1$; the agent's dominant share is the fraction it receives of such a resource.

**Progressive filling in rounds.** Start with surplus $s_{r1}=1$ for every resource and active set $S_1=N$. In round $t\ge 1$, let $L_{rt}=\sum_{i\in S_t}d_{ir}$ be the load on resource $r$. The increment is

$$\theta_t = \min_{r\in R:\,L_{rt}>0}\frac{s_{rt}}{L_{rt}},$$

with $\theta_t=0$ if no load is positive. Agent $i$ receives the fraction $A_{irt}=\theta_t d_{ir}$ of resource $r$ if $i\in S_t$, and $A_{irt}=0$ otherwise. Subtract the allocated amounts from the surpluses, and let $S_{t+1}$ be the agents of $S_t$ all of whose demanded resources ($d_{ir}>0$) still have positive surplus:

$$s_{r,t+1}=s_{rt}-\theta_t L_{rt},\qquad S_{t+1}=\{i\in S_t:\ \forall r\in R,\ d_{ir}>0\implies s_{r,t+1}>0\}.$$

DRF returns the allocation $A_{ir}=\sum_{t=1}^n A_{irt}$, with $A_{ir}\ge 0$ and $\sum_{i\in N} A_{ir}\le 1$ for each $r$. If $N$ is empty there are no rounds to sum and the allocation is empty. If $R$ is empty, only an empty agent set admits task demands.

## Remarks

The source's claims beyond the statement above.

Dominant resource fairness (DRF) applies max-min fairness to dominant shares: it raises every agent's dominant share at the same rate, with resources in proportion to demands, freezing agents whose resources run out. (Ghodsi et al., Appendix A.1)

*Boundaries.* DRF is defined for divisible resources and tasks. A cluster scheduler implements it approximately, by repeatedly launching a task of the user with the lowest dominant share while the task fits. For indivisible tasks, Ghodsi et al. (Section 6.2, Theorem 7) consider a cluster of $K$ machines and assume that every user's demands are strictly positive and that every machine holds at least the *max-task* $\langle \max_i D_{i1}, \dots, \max_i D_{im} \rangle$, the componentwise maximum of the users' task demand vectors, so that any task fits on any machine. Their procedure fills one machine at a time, each time giving a task to the user with the lowest dominant share, and moves to the next machine once less than a max-task remains free on the current one. When it ends, the users' allocations of their dominant resources differ from those of the continuous allocation by at most one max-task, in the sense that no user is ahead of another by more than one max-task relative to the continuous allocation. (Ghodsi et al., Section 4.2, Algorithm 1, and Section 6.2, Theorem 7)

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version (page numbers 3:1–3:22 as printed there). Section 2.1, Eq. (1) ($x = 1/\max_r \sum_i d_{ir}$) and the 9 CPU / 18 GB example (pp. 3:4–3:5); Section 3, the zero-demand example, including the second round in which agent 1 receives the unallocated half of resource 1, and Algorithm 1 (ExtendedDRF, rounds with surpluses $s_{rt}$) (pp. 3:7–3:8).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 4.1 (example: three and two tasks, dominant shares 2/3), Section 4.2 and Algorithm 1 (task-by-task scheduling of the user with the lowest dominant share), Section 6.2 and Theorem 7 (discrete allocations within one max-task, under the stated assumptions), Appendix A.1 (progressive filling); evaluation sections are empirical.
