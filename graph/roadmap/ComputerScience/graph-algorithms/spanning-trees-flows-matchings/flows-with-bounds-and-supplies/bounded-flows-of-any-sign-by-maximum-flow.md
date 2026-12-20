# Flows with bounds of any sign and supplies by maximum flow

Let $G$ be a finite directed graph with real bounds $l \le u$ on its arcs and prescribed net inflows $b_v$ with $\sum_v b_v = 0$, and let $B$ be its vertex–arc incidence matrix, the column of an arc $e$ from $t(e)$ to $h(e)$ being $\mathbf 1_{h(e)} - \mathbf 1_{t(e)}$ (zero for a loop). Put $r = b - Bl$, the net inflow still required after sending $l$. Add a source $s^*$ with an arc $s^* \to v$ of capacity $-r_v$ for each $v$ with $r_v < 0$, a sink $t^*$ with an arc $v \to t^*$ of capacity $r_v$ for each $v$ with $r_v > 0$, and give each arc $e$ of $G$ capacity $u_e - l_e$. A flow $f$ with $l \le f \le u$ and $Bf = b$ exists if and only if the maximum $s^*$–$t^*$ flow value equals $\sum_{v : r_v > 0} r_v$; then $f = l + g$ for the restriction $g$ of any maximum flow to the arcs of $G$. If moreover $l$, $u$ and $b$ are integral, an integral such $f$ exists.

Proof. $f$ is feasible exactly when $g = f - l$ satisfies $0 \le g \le u - l$ and $Bg = r$. Such a $g$ together with saturated source and sink arcs is an $s^*$–$t^*$ flow of value $\sum_{r_v > 0} r_v$, which is the capacity of the cut $\{s^*\}$; conversely a flow of that value saturates every source and sink arc, so its restriction satisfies $Bg = r$. For integrality, all capacities of the auxiliary network are then integral, and an integral maximum flow gives an integral $g$.

## Depends on

- [Is Bounded Flow](../bounded-circulations/is-bounded-flow.md): flows within bounds $l \le f \le u$ of any sign with prescribed net inflows $Bf = b$.
- [Incidence matrix times an arc vector is net inflow](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/incidence-mul-vec.md): the vertex–arc incidence matrix $B$ and $(Bf)_v$ as flow in minus flow out.
- [Feasible flow on an arc network](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/is-arc-feasible.md): the $s^*$–$t^*$ flows of the auxiliary network.

## Proof depends on

- [Flows with bounds and supplies by maximum flow](bounded-flows-with-supplies-by-maximum-flow.md): the same construction and conclusions when $0 \le l \le u$.

## Expansion

[Flows with bounds and supplies by maximum flow](bounded-flows-with-supplies-by-maximum-flow.md) states this result when $0 \le l \le u$, which is the setting of its sources. A sound expansion specifies the remaining step and links its statement, with a source that settles it or a Lean proof.

- Translation of signed bounds: for $k(e) = \max(0, -l(e))$, a map $f$ satisfies $l \le f \le u$ and $Bf = b$ exactly when $f + k$ satisfies $l + k \le f + k \le u + k$ and $B(f + k) = b + Bk$, where $l + k \ge 0$. The translated data have the same capacities $u - l$ and the same $r = b - Bl$, so the same auxiliary network, and $k$ is integral when $l$ is.

J. Erickson's notes *Balances and Pseudoflows* (version of 28 December 2018), §F.4, in the passage on lower bounds on edges, pp. 7–8, allow negative lower bounds by reading negative flow on an arc as flow on its reversal and start from the pseudoflow $\max(\ell, 0)$; they compute a maximum flow by that different construction and do not state the reduction above.

## Background

- [Hoffman's circulation theorem](../hoffman-circulation-theorem.md): the cut condition for the same feasibility problem.

## Sources

- J. Kleinberg and É. Tardos, *Algorithm Design*, Pearson, 2005; lecture slides by K. Wayne, §7.7 Circulation with supplies, demands, and lower bounds, <https://www.cs.princeton.edu/~wayne/kleinberg-tardos/pdf/07NetworkFlowII-2x2.pdf>
