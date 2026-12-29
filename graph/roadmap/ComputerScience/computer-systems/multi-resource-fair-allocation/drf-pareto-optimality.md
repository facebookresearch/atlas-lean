# Pareto optimality of DRF

Let $N$ and $R$ be finite nonempty sets of users and resources, respectively. Each resource has unit supply. Resources and tasks are divisible. Each user $i\in N$ has an unlimited supply of identical tasks that require at least one resource. Write $d_{ir}$ for the fraction of resource $r$ needed per task divided by the largest such fraction for user $i$. These normalized demands satisfy $d_{ir} \ge 0$ for $r \in R$ and $\max_{r \in R} d_{ir} = 1$. User $i$ evaluates a nonnegative bundle $b=(b_r)_{r\in R}$ by its Leontief utility

$$u_i(b)=\max\{y\in\mathbb{R}_{\ge 0} : y d_{ir}\le b_r\text{ for every }r\in R\}.$$

Let $A$ be the allocation by unweighted dominant resource fairness (DRF) with progressive filling in rounds. Write $A_i=(A_{ir})_{r\in R}$ for user $i$'s bundle of resource shares.

Let $B$ be any other feasible allocation: its bundles $B_i=(B_{ir})_{r\in R}$ are nonnegative and $\sum_{i\in N}B_{ir}\le 1$ for every $r\in R$. If $u_i(B_i)>u_i(A_i)$ for some $i\in N$, then $u_j(B_j)<u_j(A_j)$ for some $j\in N$.

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)
- [Dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md)

## Proof depends on

- [Each user needs a resource saturated by DRF](drf-saturated-resource.md)

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf>, Appendix A.1 and A.2, Lemma 8, equation (1) and Theorem 9 (p. 13).
- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040), [journal version](https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf), Sections 2.1 to 2.3 (pp. 3:5 to 3:6) and Section 3 (equal weights, Algorithm 1 and Theorem 3.1, pp. 3:7 to 3:8).
