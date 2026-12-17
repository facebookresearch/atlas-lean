# Abdulkadiroğlu–Sönmez: top trading cycles for house allocation with existing tenants

When some agents already occupy houses and others are newcomers, the top trading cycles mechanism driven by a priority ordering, which the you-request-my-house-I-get-your-turn procedure also computes, is Pareto efficient, individually rational for the existing tenants, and strategy-proof.

**Theorem (Abdulkadiroğlu and Sönmez, 1999).** Let $I_E$ (existing tenants) and $I_N$ (newcomers) be disjoint finite sets of agents with $I=I_E\cup I_N$. Each tenant $i\in I_E$ occupies a house $h_i$, distinct tenants occupying distinct houses; let $H_O=\{h_i:i\in I_E\}$, let $H_V$ be a finite set of vacant houses disjoint from $H_O$, and let $h_0$ be the null house, meaning no house. Each agent $i$ has a strict preference $P_i$ over $H=H_O\cup H_V\cup\{h_0\}$ in which $h_0$ is ranked last. A matching assigns to every agent an element of $H$ so that every element of $H_O\cup H_V$ is assigned to at most one agent; any number of agents may be assigned $h_0$, and no relation between the numbers of agents and houses is assumed. A matching is individually rational if no tenant $i$ prefers $h_i$ to his assignment, and Pareto efficient if no other matching is weakly preferred by every agent and strictly preferred by some agent. A mechanism maps each reported profile to a matching; it is strategy-proof if for every agent truthful reporting is a dominant strategy.

Fix a priority ordering $f$ of $I$. The top trading cycles mechanism $\varphi^f$ computes its matching in steps. At the first step the available houses are those of $H_V$. At each step every remaining agent points to his favorite remaining house of $H_O\cup H_V$, every remaining occupied house points to its occupant, and every available house points to the remaining agent of highest priority. This finite directed graph has at least one cycle, and its cycles are disjoint; every agent on a cycle is assigned the house he points to and is removed with it. A tenant who is removed without his own house on his cycle leaves that house behind, and it becomes available at the next step; available houses not removed stay available. The steps continue while at least one agent and at least one house remain, so there are at most $\min\{|I|,|H_O\cup H_V|\}$ steps, and every agent still present at the end is assigned $h_0$. For every ordering $f$:

1. $\varphi^f$ always selects a Pareto efficient and individually rational matching, and $\varphi^f$ is strategy-proof.
2. $\varphi^f$ coincides with the you-request-my-house-I-get-your-turn algorithm for $f$: agents are served in the order $f$, each demanding his favorite house among those still unassigned; when an agent demands the house of a tenant who is not yet served, that tenant is inserted at the top of the remaining order and demands next, the earlier demands being kept pending. When a chain $i_1,\dots,i_k$ of demands, in which $i_j$ demands the house of $i_{j+1}$, ends with $i_k$ demanding an available house $h$ (vacant, or left behind by a served tenant), $i_k$ receives $h$ and each $i_j$ with $j<k$ receives $h_{i_{j+1}}$. When the demands close a loop of tenants, each demanding the house of the next, every tenant of the loop receives the house he demands.

With no tenants $\varphi^f$ is the serial dictatorship induced by $f$, and with no newcomers and no vacant houses it is Gale's top trading cycles algorithm for housing markets.

## Expansion

Individual rationality holds because a tenant's own house points to him for as long as he remains, so it cannot leave before he does, and he always points to a house he likes at least as well. Pareto efficiency follows by induction on the steps: an agent removed at a step receives his favorite house among those remaining, so improving him requires a house removed earlier, which would make an agent removed earlier worse off. For strategy-proofness, fix the other reports and compare a report $Q_i$, under which agent $i$ leaves at step $T$ through a cycle $(h,j_1,\dots,j_k,i)$, with the truthful report, under which he leaves at step $T^*$. Before $\min\{T,T^*\}$ agent $i$ is on no cycle in either run, so the same cycles form and the same agents and houses remain at the start of that step. If $T^*\ge T$, then under truthful reporting the chain from $h$ to $i$ persists for as long as $i$ remains, so $i$ either obtains something at least as good as $h$ or joins that cycle and obtains $h$; if $T^*<T$, then at step $T^*$ agent $i$ receives his favorite remaining house, and $h$ is still remaining. For the equivalence, each chain or loop resolved by the second algorithm is a top trading cycle for the current remaining agents and houses, and the outcome of the top trading cycles algorithm does not change if cycles are removed one at a time, because a cycle that is not removed persists to the next step.

Key unstated prerequisites needed before this node is ready for formalization:

- every finite directed graph in which each vertex has out-degree one contains a cycle, and these cycles are vertex-disjoint
- well-definedness and termination of the step-by-step algorithm, including the bookkeeping of available houses
- invariance of the outcome under removing one cycle at a time, used for the equivalence of the two algorithms

## Depends on

- [Top trading cycles for housing markets](../housing-markets/top-trading-cycles-for-housing-markets.md)

## Proof depends on

- [Top trading cycles for housing markets](../housing-markets/top-trading-cycles-for-housing-markets.md)

## Sources

- Atila Abdulkadiroğlu and Tayfun Sönmez, "House allocation with existing tenants", Journal of Economic Theory 88(2), 1999, pp. 233–260, [https://doi.org/10.1006/jeth.1999.2553](https://doi.org/10.1006/jeth.1999.2553) (Section 3 for the model; Section 5 for the algorithm, Remark 1, Propositions 1 and 2, Lemma 1, Theorem 1, and Section 5.4 with Theorem 3).
