# Sharing incentive and Pareto efficiency preclude resource monotonicity

No multi-resource allocation policy can guarantee every user its equal-split value, waste nothing that someone could use, and never hurt anyone when capacity is added.

**Theorem (Ghodsi et al.).** In the Leontief multi-resource allocation model with divisible resources and tasks, no allocation mechanism satisfies sharing incentive, Pareto optimality and resource monotonicity together.

Resource monotonicity is measured in absolute units: the number of tasks $t_i$ each agent can run, with absolute task demands held fixed while totals grow. The proof is a two-agent instance: one unit of each of two resources, absolute task demands $\langle 2, 1\rangle$ and $\langle 1, 2\rangle$. Pareto optimality forces one agent, say the first, to receive more than half of resource 1. Raising the total of resource 2 to four units then forces, by the sharing incentive, both agents to receive exactly half of resource 1, so the first agent's number of tasks must fall.

*Consequences.* Dominant resource fairness, being sharing-incentive and Pareto optimal, violates resource monotonicity, and so does every other mechanism with those two properties (competitive equilibrium from equal incomes included). For a cluster this means that adding machines of one type can, under any such policy, reduce some user's number of running tasks.

*Boundaries.* The impossibility is for mechanisms required to satisfy the properties on all demand profiles; a particular profile may admit allocations with all three. It concerns divisible Leontief demands; it does not rely on strategic behaviour.

## Depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Proof depends on

- [Leontief multi-resource allocation model](leontief-multi-resource-allocation-model.md)

## Expansion

Absolute units throughout: totals $\Omega = (1, 1)$ before and $\Omega' = (1, 4)$ after; one task of agent 1 needs $\delta_1 = (2, 1)$ and one task of agent 2 needs $\delta_2 = (1, 2)$, so $t_i(a_i) = \max\{y : a_i \ge y\,\delta_i\}$. (1) Before: the equal split gives each agent $(1/2, 1/2)$, worth $t_1 = \min(\tfrac{1/2}{2}, \tfrac{1/2}{1}) = 1/4$ and $t_2 = 1/4$. SI therefore requires $t_1 \ge 1/4$, which needs $a_{11} \ge 1/2$, and $t_2 \ge 1/4$, which needs $a_{22} \ge 1/2$. (2) If both agents were held at $t_1 = t_2 = 1/4$ with no excess, they would use $2 \cdot \tfrac14 + 1 \cdot \tfrac14 = 3/4$ of each resource, leaving $1/4$ of each that could raise either agent's tasks: a Pareto improvement. So by PO some agent has $t_i > 1/4$; by symmetry say agent 1, which then holds $a_{11} \ge 2 t_1 > 1/2$ units of resource 1. (3) After: the equal split gives each agent $(1/2, 2)$, worth $t_1 = \min(\tfrac{1/2}{2}, \tfrac{2}{1}) = 1/4$ and $t_2 = \min(\tfrac{1/2}{1}, \tfrac{2}{2}) = 1/2$. SI now requires $a_{11} \ge 2 \cdot \tfrac14 = 1/2$ and $a_{21} \ge 1 \cdot \tfrac12 = 1/2$; as resource 1 still totals one unit, $a_{11} = a_{21} = 1/2$. (4) Agent 1 can then run at most $a_{11}/2 = 1/4$ tasks, fewer than the $t_1 > 1/4$ it ran before, although the totals only increased and its task demand did not change: resource monotonicity fails.

## Sources

- A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, "Dominant resource fairness: fair allocation of multiple resource types", *8th USENIX Symposium on Networked Systems Design and Implementation (NSDI 11)*, Boston, MA, 2011; open publisher copy: <https://www.usenix.org/legacy/event/nsdi11/tech/full_papers/Ghodsi.pdf> (numbering as in this conference version; the UC Berkeley technical report UCB/EECS-2011-18 numbers its results differently). Section 6.1.3 ("Resource Monotonicity vs. Sharing Incentives and Pareto efficiency"), Theorem 6 and its proof with demands $\langle 2,1\rangle$, $\langle 1,2\rangle$ and resource 2 increased by a factor of 4; Table 2 (DRF and CEEI violate resource monotonicity).
