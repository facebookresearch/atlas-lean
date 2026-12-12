# Garg–Vazirani–Yannakakis theorem: O(log k) approximation and flow-cut gap for Minimum Multicut

The Minimum Multicut problem on undirected graphs with $k$ terminal pairs admits an $O(\log k)$-approximation via LP rounding and region growing, proving a tight $O(\log k)$ bound on the multicommodity max-flow min-cut gap.

**Theorem (Garg, Vazirani, and Yannakakis, 1996).** Let $G = (V, E, c)$ be an undirected graph with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$ and $k \ge 2$ source-sink pairs $(s_1, t_1), \dots, (s_k, t_k)$. Let $F^*$ be the value of a maximum sum (aggregate) multicommodity flow (equivalently, by LP duality, the value of the standard distance LP relaxation for Minimum Multicut). Then there is a polynomial-time algorithm computing a multicut $C \subseteq E$ separating every pair $(s_i, t_i)$ whose capacity satisfies

$$
c(C) \le 4 \ln(k + 1) \cdot F^* \le 4 \ln(k + 1) \cdot \mathrm{OPT}_{\mathrm{MC}}(G).
$$

Moreover, on constant-degree expanders the multicommodity max-flow min-cut gap is $\Omega(\log k)$, so the $O(\log k)$ bound is tight up to a constant factor.

## Depends on

- [Max-flow min-cut theorem for arc networks](../../../GraphTheory/matchings-and-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)

## Proof depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)

## Expansion

Formalize the Minimum Multicut LP relaxation (assigning nonnegative lengths $d(e)$ to edges so every $s_i$–$t_i$ path has length at least $1$, minimizing $\sum_e c(e) d(e)$) and its dual (maximum multicommodity flow). Implement the Garg–Vazirani–Yannakakis region-growing rounding algorithm: iteratively pick an unseparated source $s_i$, grow a metric ball $B(s_i, r)$ of radius $r < 1/2$, define the volume $V(r) = \frac{F^*}{k} + \sum_{e \subseteq B(s_i, r)} c(e) d(e) + \sum_{e \in \delta(B(s_i, r))} c(e) (r - \mathrm{dist}(s_i, u_e))$, and prove by differential/piecewise-linear calculus that some radius $r < 1/2$ satisfies $c(\delta(B(s_i, r))) \le 2 \ln(k + 1) V(r)$. Charge cut capacities to disjoint ball volumes to obtain $c(C) \le 4 \ln(k + 1) F^*$.

## Sources

- N. Garg, V. V. Vazirani, and M. Yannakakis, "Approximate max-flow min-(multi)cut theorems and their applications", *SIAM Journal on Computing* 25(2) (1996), 235–251 (conference version: *STOC 1993*, 698–707).
