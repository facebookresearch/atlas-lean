# Group strategyproofness of DRF

Let $N$ and $R$ be finite nonempty sets of users and resources, respectively. Each resource has unit supply. Resources and tasks are divisible. Each user $i\in N$ has an unlimited supply of identical tasks that require at least one resource. Write $d_{ir}$ for the fraction of resource $r$ needed per task divided by the largest such fraction for user $i$. These normalized demands satisfy $d_{ir} \ge 0$ for $r \in R$ and $\max_{r \in R} d_{ir} = 1$. Write $d$ for this demand profile. User $i$ evaluates a nonnegative bundle $b=(b_r)_{r\in R}$ by its Leontief utility

$$u_i(b)=\max\{y\in\mathbb{R}_{\ge 0} : y d_{ir}\le b_r\text{ for every }r\in R\}.$$

Fix any nonempty coalition $C\subseteq N$. Let $d'$ be any profile of normalized demands agreeing with $d$ outside $C$: $d'_{jr}=d_{jr}$ for all $j\in N\setminus C$ and $r\in R$. Run unweighted dominant resource fairness (DRF) by progressive filling in rounds on each profile. Write $A_i$ and $A'_i$ for the bundles of resource shares assigned to $i$ under $d$ and $d'$, respectively.

At least one member of $C$ does not strictly gain when both bundles are evaluated at the member's true demands:

$$\exists i\in C,\qquad u_i(A'_i)\le u_i(A_i).$$

This includes individual strategyproofness: for $C=\{i\}$, user $i$ cannot improve by changing its report, whatever the fixed reports of the others.

## Depends on

- [Task demands of the Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)
- [Dominant resource fairness mechanism](dominant-resource-fairness-allocation-rule.md)

## Proof depends on

- [Each user needs a resource saturated by DRF](drf-saturated-resource.md)

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf>, Appendix A.1 and A.2, Theorem 12 for one user changing reports (pp. 13 to 14).
- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040), [journal version](https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf), Sections 2.1 to 2.3 (pp. 3:5 to 3:6) and Section 3, Algorithm 1, Theorem 3.1 and Lemma 3.2 with equal weights (pp. 3:7 to 3:11).
