# Min-cost offset flows solve UTEJC

This page concerns the arc-only transcript expression cover problem UTEJC on a splicing graph. A minimum-cost flow on the offset network is read back on the arcs of the graph as coverage plus offset. The question is what this function on the arcs is, and how it relates to weighted transcript paths that fit the arc coverages best.

**Setting.** A splicing graph is a directed acyclic graph $G = (V, E)$ whose nodes are exon segments and whose arcs are observed splice junctions, with nonnegative arc coverages $\mathrm{cov}(u,v)$, a set $S$ of sources and a set $T$ of sinks. For every arc let $f_{uv} : [0, \infty) \to [0,\infty)$ be a convex nondecreasing penalty of the absolute deviation (for instance $f(x) = x$, $f(x) = x^2$, or $f(x) = x/\mathrm{cov}$). The source assumes convex cost functions $f_{uv} : \mathbb{R} \to \mathbb{R}$ applied to the absolute deviation. The page restricts to convex functions that are nondecreasing on $[0,\infty)$, because only then is $x \mapsto f(|x|)$ convex, which the reduction to a convex-cost flow needs (for $f(x) = (x-1)^2$, $f(|x|)$ is not convex: it equals $1$ at $x = 0$ and $0$ at $x = \pm1$).

**Unannotated transcript expression junction cover (UTEJC).** Find a finite tuple $\mathcal P$ of paths from $S$ to $T$ and expression levels $e(P) \ge 0$ minimizing

$$\sum_{(u,v) \in E} f_{uv}\Big(\Big|\mathrm{cov}(u,v) - \sum_{P \ni (u,v)} e(P)\Big|\Big),$$

where $\sum_{P \ni (u,v)}$ runs over the paths of $\mathcal P$ through the arc $(u,v)$.

**Offset network.** For UTEJC on $G$ build a flow network $N^*$ (flows satisfy, at each node $w$, out-flow minus in-flow $= q_w$, and $0 \le x \le$ capacity):

1. keep every arc $(u,v) \in E$ with infinite capacity and cost $f_{uv}$, and add the reverse arc $(v,u)$ with capacity $\mathrm{cov}(u,v)$ and cost $f_{uv}$;
2. add a super-source $s_0$ and super-sink $t_0$, arcs $(s_0, s)$ for $s \in S$, $(t, t_0)$ for $t \in T$ and $(t_0, s_0)$, all of infinite capacity and zero cost;
3. for each $v \in V$ let $d_v = \sum_{w} \mathrm{cov}(v,w) - \sum_{u} \mathrm{cov}(u,v)$; if $d_v > 0$ add an arc $(v, t^*)$ of capacity $d_v$ and zero cost, if $d_v < 0$ add an arc $(s^*, v)$ of capacity $-d_v$ and zero cost; give all original nodes supply $0$ and set the supplies of $s^*$ and $t^*$ to $-\sum_{d_v<0} d_v$ and $-\sum_{d_v > 0} d_v$ respectively, so these arcs must be saturated.

Here $q_w$ is the supply of the node $w$. A minimum-cost flow on $N^*$ is a flow that minimizes the sum, over all arcs of $N^*$, of the arc's cost function at the arc's flow value. A decomposition of $x$ into weighted source-to-sink paths is a finite family of paths $P_1, \dots, P_k$ from $S$ to $T$ with weights $w_i \ge 0$, such that $x_{uv} = \sum_{i : (u,v) \in P_i} w_i$ for every $(u,v) \in E$. With expression levels $e(P_i) = w_i$, such a family is a candidate solution of UTEJC.

**Theorem.** Let $x^*$ be a minimum-cost flow on $N^*$ and define, for $(u,v) \in E$,

$$x_{uv} = \mathrm{cov}(u,v) + x^*_{uv} - x^*_{vu} \ \ (\ge 0).$$

Then (1) $x$ is conserved at every node of $V \setminus (S \cup T)$; (2) the total flow leaving $S$ equals the total flow entering $T$; and (3) every decomposition of $x$ into weighted source-to-sink paths is an optimal solution of UTEJC on $G$.

## Expansion

At a minimum-cost flow, at most one of $x^*_{uv}, x^*_{vu}$ is positive: cancelling $\min(x^*_{uv}, x^*_{vu})$ on both keeps feasibility and strictly lowers the cost. Hence $x^*_{uv} - x^*_{vu}$ is the signed offset by which the explained expression departs from the measured coverage, and the capacity $\mathrm{cov}(u,v)$ of the reverse arc keeps $x_{uv} \ge 0$. The saturated arcs at $s^*, t^*$ inject exactly the coverage imbalance $d_v$ at each node, so the offsets repair conservation, which gives (1); flow through $(t_0, s_0)$ gives (2). Path systems with expressions correspond to conservative nonnegative flows on $G$ and conversely, and conservative flows on $G$ correspond to flows on $N^*$, with UTEJC cost $\sum f_{uv}(|x_{uv} - \mathrm{cov}(u,v)|) = \sum f_{uv}(x^*_{uv}) + f_{uv}(x^*_{vu})$ when only one offset is nonzero; so $x^*$ minimizes the UTEJC objective, which gives (3).

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Methods, Theorem 1 (with the definition of $x$ from $x^*$ just before it), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
