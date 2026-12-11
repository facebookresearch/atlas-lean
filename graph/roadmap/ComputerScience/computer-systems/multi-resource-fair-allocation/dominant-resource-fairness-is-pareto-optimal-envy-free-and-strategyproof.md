# Dominant resource fairness is Pareto optimal, envy-free and strategyproof

DRF satisfies all four standard properties at once: sharing incentive, envy-freeness, Pareto optimality and even group strategyproofness.

**Theorem.** In the Leontief multi-resource allocation model with divisible resources and tasks, the dominant resource fairness mechanism (in its round-based form, which allows zero demands) is

1. Pareto optimal,
2. sharing-incentive: every agent's dominant share is at least $1/n$, so it is at least as well off as with an equal split,
3. envy-free, and
4. group strategyproof, hence strategyproof: no coalition of agents can misreport demands so that every member strictly gains.

If moreover all demands are strictly positive, then all agents receive the same dominant share $1/\max_r \sum_i d_{ir}$, and DRF is population monotone.

*Example.* With two resources and ten agents, the first with demand $\langle 1, 0\rangle$ and nine with $\langle 0, 1\rangle$, DRF gives the first agent all of resource 1 and each other agent $1/9$ of resource 2. If the first agent falsely reports $\langle 1, 1\rangle$, it receives only $1/10$ of each resource: over-reporting can hurt the liar.

*Boundaries.* DRF does not satisfy resource monotonicity, and no mechanism that is both sharing-incentive and Pareto optimal can. Without strictly positive demands DRF need not be population monotone and need not equalize dominant shares. The properties are proved for divisible resources and tasks; with indivisible tasks no mechanism satisfies PO, SI and SP together. Pareto optimality here is with respect to the agents' Leontief utilities, not to total machine utilization.

## Depends on

- [Dominant resource fairness mechanism](dominant-resource-fairness-mechanism.md)
- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

- [Dominant resource fairness mechanism](dominant-resource-fairness-mechanism.md)
- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Expansion

Proof structure (unweighted case). (1) *Non-wasteful and saturating:* every agent's allocation is proportional to its demand, and every agent ends frozen at a saturated resource it demands. (2) *PO:* to raise agent $i$'s utility one must raise its share of every resource it demands, including a saturated one; that resource is fully used, so some other agent using it must lose some of it, and by proportionality that agent's utility falls. (3) *SI:* in round 1, $\sum_{i} d_{ir} \le n$ for every $r$ (each $d_{ir} \le 1$), so $\theta_1 \ge 1/n$ and every agent already receives at least $1/n$ of its dominant resource; by non-wastefulness this is worth at least the equal split. (4) *EF:* if $j$ was frozen no later than $i$, $j$'s share of any resource $i$ demands is at most $i$'s dominant share times $j$'s normalized demand, so $j$'s bundle lets $i$ use no more than its own dominant share; if $j$ was frozen later, $j$ does not demand some resource $i$ demands, and $j$'s bundle contains none of it. (5) *GSP:* for a misreporting coalition consider the member whose true allocation is frozen first; a strict gain would need more of its saturating resource, which requires the coalition's misreports to delay that resource's saturation without taking it from that member, and the TEAC paper's case analysis (Lemma 3.2) shows this is impossible. (6) *Positive demands:* every agent uses every resource, so the first saturation freezes all agents at the common share $x$; removing an agent can only raise $x$, giving population monotonicity.

## Sources

- D. C. Parkes, A. D. Procaccia and N. Shah, "Beyond dominant resource fairness: extensions, limitations, and indivisibilities", *ACM Transactions on Economics and Computation* 3(1), Article 3 (March 2015), doi:[10.1145/2739040](https://doi.org/10.1145/2739040); open author copy of the journal version: <https://www.cs.toronto.edu/~nisarg/papers/beyondDRF.teac.pdf> (page numbers 3:1–3:22 as printed there). Theorem 3.1 (ExtendedDRF is PO, SI, EF and GSP, with weights and zero demands, p. 3:8) and Lemma 3.2 (GSP, p. 3:9); Theorem 5.1 (indivisibilities, p. 3:16).
- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy: <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf> (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Appendix A.2: Lemma 8, Theorem 9 (Pareto efficiency), Theorem 10 (sharing incentive and bottleneck fairness), Theorem 11 (envy-freeness), Theorem 12 (strategyproofness) with the ten-user example, Theorems 13–14 (equal dominant shares and population monotonicity for strictly positive demands); Section 6.1.3, Theorem 6.
