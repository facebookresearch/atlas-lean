# Flows with bounds and supplies by maximum flow

Let $V$ and $E$ be finite sets, either of which may be empty, and let each arc $e \in E$ run from its tail $t(e) \in V$ to its head $h(e) \in V$; parallel arcs and loops are allowed. Let $B$ be the signed incidence matrix, $B_{ve} = [h(e) = v] - [t(e) = v]$, where $[P]$ is $1$ if $P$ holds and $0$ otherwise, so that for $g : E \to \mathbb{R}$ the entry $(Bg)_v$ is the flow into $v$ minus the flow out of $v$, and a loop contributes nothing. Let $l, u : E \to \mathbb{R}$ be bounds with $0 \le l(e) \le u(e)$ for every arc, and let $b : V \to \mathbb{R}$ be prescribed net inflows with $\sum_{v \in V} b_v = 0$. A *flow with bounds $l, u$ and net inflows $b$* is a map $f : E \to \mathbb{R}$ with $l(e) \le f(e) \le u(e)$ for every arc and $Bf = b$.

Put $r = b - Bl$, the net inflow still required at each vertex after sending $l(e)$ along every arc $e$, and $R = \sum_{v \,:\, r_v > 0} r_v$. The auxiliary network $N$ has as vertices those of $V$ and two new distinct vertices $s^*$ and $t^*$, and these arcs: each arc $e \in E$, with the same tail and head and capacity $u(e) - l(e)$; for each $v \in V$ with $r_v < 0$, an arc $s^* \to v$ of capacity $-r_v$; and for each $v \in V$ with $r_v > 0$, an arc $v \to t^*$ of capacity $r_v$. Every capacity of $N$ is nonnegative. An arc-feasible $s^*$–$t^*$ flow of $N$ is a map $\varphi$ on the arcs of $N$ with $0 \le \varphi \le$ capacity on every arc and net inflow $0$ at every vertex of $V$; its value is the flow out of $s^*$ minus the flow into $s^*$.

1. A flow with bounds $l, u$ and net inflows $b$ exists if and only if the maximum value of an arc-feasible $s^*$–$t^*$ flow of $N$ equals $R$.
2. If $\varphi$ is an arc-feasible $s^*$–$t^*$ flow of $N$ of value $R$ and $g$ is its restriction to $E$, then $l + g$ is a flow with bounds $l, u$ and net inflows $b$. Conversely, if $f$ is such a flow, the map equal to $f - l$ on $E$ and to the capacity on each new arc is an arc-feasible $s^*$–$t^*$ flow of $N$ of value $R$.
3. If $l$, $u$ and $b$ take integer values, then every capacity of $N$ is a nonnegative integer and $N$ has an integer-valued arc-feasible $s^*$–$t^*$ flow of maximum value. If moreover a flow with bounds $l, u$ and net inflows $b$ exists, then $l + g$, for the restriction $g$ to $E$ of any integer-valued arc-feasible $s^*$–$t^*$ flow of maximum value, is an integer-valued flow with bounds $l, u$ and net inflows $b$.

Degenerate cases. If $R = 0$, in particular if $V$ is empty, then $r = 0$, $N$ has no new arcs, the maximum value is $0$, and $l$ itself is a flow with bounds $l, u$ and net inflows $b$. An arc with $l(e) = u(e)$ gets capacity $0$, and a loop of $E$ stays a loop of $N$, whose flow changes no net inflow.

## Proof sketch

Summing over $V$, $\sum_v r_v = \sum_v b_v - \sum_v (Bl)_v = 0$, so the total capacity of the arcs leaving $s^*$ equals $R$. No arc enters $s^*$, so the value of a flow of $N$ is its total flow on the arcs leaving $s^*$, at most $R$. A map $f$ satisfies $l \le f \le u$ and $Bf = b$ exactly when $g = f - l$ satisfies $0 \le g \le u - l$ and $Bg = r$. Extending such a $g$ by the capacities on the new arcs gives net inflow $(Bg)_v + \max(-r_v, 0) - \max(r_v, 0) = 0$ at every $v \in V$, and value $R$. Conversely, a flow of value $R$ saturates every arc leaving $s^*$; the net inflows of $N$ sum to $0$ and vanish on $V$, so the flow into $t^*$ is $R$ and saturates every arc entering $t^*$, and then $(Bg)_v = r_v$ at every $v \in V$. This gives item 2. A maximum flow of $N$ exists by the max-flow min-cut theorem for arc networks, since $s^* \ne t^*$ and the capacities are nonnegative; with this bound and item 2 this gives item 1. For item 3, the capacities $u(e) - l(e)$ and $|r_v|$ are nonnegative integers, the integral max-flow min-cut theorem for arc networks gives an integer-valued flow of maximum value among all real arc-feasible flows, and items 1 and 2 apply to it.

## Depends on

- [Is Bounded Flow](../bounded-circulations/is-bounded-flow.md): flows within bounds $l \le f \le u$ with prescribed net inflows $Bf = b$.
- [Incidence matrix times an arc vector is net inflow](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/incidence-mul-vec.md): the signed incidence matrix $B$ and $(Bg)_v$ as flow in minus flow out.
- [Feasible flow on an arc network](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/is-arc-feasible.md): arc-feasible $s^*$–$t^*$ flows of $N$.

## Proof depends on

- [Node sum of an incidence transfer is zero](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/sum-incidence-matrix-mul-vec-eq-zero.md): $\sum_v r_v = 0$, and the flow into $t^*$ equals the value.
- [Incidence matrix times an arc vector is net inflow](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/incidence-mul-vec.md): the net inflow of $N$ at a vertex of $V$ is $(Bg)_v$ plus the flow on its new arcs.
- [Max-flow min-cut theorem for arc networks](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/arc-max-flow-min-cut.md): a maximum arc-feasible flow of $N$ exists; used for item 1.
- [Exists nat arc max flow min cut](../integral-flows-in-arc-networks/exists-nat-arc-max-flow-min-cut.md): under natural capacities, a natural-valued arc-feasible flow maximizes the value over all real arc-feasible flows; used for item 3.

## Related topics

- [Hoffman's circulation theorem](../hoffman-circulation-theorem.md): the cut condition for a circulation within bounds, the case $b = 0$ of the same feasibility problem.

## Sources

- J. Kleinberg and É. Tardos, *Algorithm Design*, Pearson, 2005, §7.7 (not read; unverified).
- K. Wayne, lecture slides for Kleinberg and Tardos, *Algorithm Design*, "7. Network Flow II", last updated 14 January 2020, <https://www.cs.princeton.edu/~wayne/kleinberg-tardos/pdf/07NetworkFlowII-2x2.pdf>: slide 45 (flows with capacities $c \ge 0$ and net inflows $d(v)$), slide 46 (the new source and sink with arcs of capacity $-d(v)$ and $d(v)$; a flow with net inflows $d$ exists if and only if the new network has a maximum flow of value $D = \sum_{d(v) > 0} d(v) = \sum_{d(v) < 0} -d(v)$, which saturates every arc leaving the source and every arc entering the sink), slide 47 (with integer capacities and net inflows, an integer-valued flow exists whenever a flow exists, by the maximum-flow formulation and integrality of maximum flows), and slides 48–49 (lower bounds: send $\ell(e)$ along each arc and change the net inflows of its endpoints; $f$ is a flow for the bounds if and only if $f - \ell$ is a flow for the new data; the integer version). The slides take $0 \le \ell \le c$, as this page does.
- J. Erickson, *Algorithms*, supplementary chapter F, "Balances and Pseudoflows" (version of 28 December 2018), <https://jeffe.cs.illinois.edu/teaching/algorithms/notes/F-pseudoflows.pdf>, §F.2, pp. 2–3: for net inflows $b$ (flow in minus flow out) and capacities $c \ge 0$, the network with a new source $s$, an arc $s \to v$ of capacity $-b(v)$ for each $b(v) < 0$ and an arc $v \to t$ of capacity $b(v)$ for each $b(v) > 0$; a flow saturating every arc leaving $s$ is a maximum flow, and either every maximum flow saturates them or none does; Lemma F.1 and its proof: a feasible flow extended by the capacities of the new arcs is such a saturating flow, and the restriction to the original arcs of any saturating flow is feasible. With slide 49 this gives item 2.
