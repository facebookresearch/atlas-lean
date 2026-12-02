# Sharing incentive and Pareto efficiency preclude resource monotonicity

No multi-resource allocation policy can guarantee every user its equal-split value, waste nothing that someone could use, and never hurt anyone when capacity is added.

**Theorem (Ghodsi et al.).** In the Leontief multi-resource allocation model with divisible resources and tasks, no allocation mechanism satisfies sharing incentive, Pareto optimality and resource monotonicity together.

The proof is a two-agent instance: equal amounts of two resources, demands $\langle 2, 1\rangle$ and $\langle 1, 2\rangle$. Pareto optimality forces one agent, say the first, to receive more than half of resource 1. Quadrupling resource 2 then forces, by the sharing incentive, both agents to receive exactly half of resource 1, so the first agent's allocation must shrink.

*Consequences.* Dominant resource fairness, being sharing-incentive and Pareto optimal, violates resource monotonicity, and so does every other mechanism with those two properties (competitive equilibrium from equal incomes included). For a cluster this means that adding machines of one type can, under any such policy, reduce some user's number of running tasks.

*Boundaries.* The impossibility is for mechanisms required to satisfy the properties on all demand profiles; a particular profile may admit allocations with all three. It concerns divisible Leontief demands; it does not rely on strategic behaviour.

## Depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Expansion

Normalize both resources to amount 1 before the change. (1) Agent 1 needs resources in ratio $2 : 1$; with the equal split $\langle 1/2, 1/2\rangle$ it can run tasks using $1/2$ of resource 1 and $1/4$ of resource 2, so SI requires it to get at least $1/2$ of resource 1 (and $1/4$ of resource 2); symmetrically agent 2 needs at least $1/2$ of resource 2 and $1/4$ of resource 1. (2) If both agents were held exactly at these SI levels, at least $1/4$ of each resource would be unused and could be given to either agent in its proportions, a Pareto improvement; so by PO some agent's utility strictly exceeds its SI level. By symmetry say agent 1; since each unit of its utility needs twice as much resource 1 as resource 2, it then holds more than $1/2$ of resource 1. (3) Now multiply the amount of resource 2 by 4. An equal split gives each agent half of resource 1 and twice the old amount of resource 2; agent 1 is then limited by resource 1 to using exactly half of it, and agent 2, whose tasks need one unit of resource 1 per two of resource 2, is also limited by resource 1 to half of it. So SI now requires each agent to receive at least half of resource 1, hence exactly half. (4) Agent 1's share of resource 1, and with it the number of tasks it can run, drops below its earlier value although resources were only added, contradicting resource monotonicity.

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011, [source text](https://www.usenix.org/conference/nsdi11/dominant-resource-fairness-fair-allocation-multiple-resource-types), Section 6.1.3 ("Resource Monotonicity vs. Sharing Incentives and Pareto efficiency"), Theorem 6 and its proof with demands $\langle 2,1\rangle$, $\langle 1,2\rangle$ and resource 2 increased by a factor of 4; Table 2 (DRF and CEEI violate resource monotonicity).
