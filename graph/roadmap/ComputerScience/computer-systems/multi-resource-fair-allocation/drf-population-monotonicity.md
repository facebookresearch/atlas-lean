# Population monotonicity of DRF for positive demands

Let $N$ and $R$ be finite nonempty sets of users and resources, respectively. Each resource has unit supply. Resources and tasks are divisible. Each user $i\in N$ has an unlimited supply of identical tasks that require at least one resource. Write $d_{ir}$ for the fraction of resource $r$ needed per task divided by the largest such fraction for user $i$. These normalized demands satisfy $d_{ir} >0$ for $r \in R$ and $\max_{r \in R} d_{ir} = 1$.

Let $A$ be the allocation by unweighted dominant resource fairness (DRF) with progressive filling in rounds. Write $A_i=(A_{ir})_{r\in R}$ for user $i$'s bundle of resource shares.

Let $k\in N$ leave and return its entire bundle. Keep all resource totals and the demands of the remaining users fixed. Write $A'$ for the allocation obtained by running DRF again on $N\setminus\{k\}$. No remaining user receives less of any resource:

$$A'_{ir}\ge A_{ir}\qquad (i\in N\setminus\{k\},\ r\in R).$$

If $k$ was the only user, there is no comparison to make.

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)
- [Dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md)

## Proof depends on

- [Pareto optimality of DRF](drf-pareto-optimality.md)

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf>, Section 3 (p. 3) and Appendix A.1 and A.2, Theorems 13 and 14 (pp. 13 to 14).
- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040), [journal version](https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf), Section 2.1, equation (1) (p. 3:5) and Section 3, the single round for positive demands (p. 3:7).
