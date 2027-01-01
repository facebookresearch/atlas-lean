# Min-cost offset flows solve UTEJC

This page concerns the arc-only transcript expression cover problem UTEJC on a splicing graph. A minimum-cost flow on the offset network is read back on the arcs of the graph as coverage plus offset. The question is what this function on the arcs is, and how it relates to weighted transcript paths that fit the arc coverages best.

**Setting.** A splicing graph is a directed acyclic graph $G = (V, E)$ whose nodes are exon segments and whose arcs are observed splice junctions, with nonnegative arc coverages $\mathrm{cov}(u,v)$, a set $S$ of sources and a set $T$ of sinks. For every arc let $f_{uv} : [0, \infty) \to [0,\infty)$ be a convex nondecreasing penalty of the absolute deviation (for instance $f(x) = x$, $f(x) = x^2$, or $f(x) = x/\mathrm{cov}$). The source assumes convex cost functions $f_v, f_{uv} : \mathbb{R} \to \mathbb{R}$ (Background, “Our contribution”). Its argument that a minimum-cost flow on the offset network has at most one nonzero offset $x^*_{uv}, x^*_{vu}$ per arc, since cancelling both by their minimum lowers the cost, needs $f_{uv}$ to be nondecreasing on $[0,\infty)$: for $f(x) = (x-1)^2$, offsets $x^*_{uv} = x^*_{vu} = 1$ cost $0$, while cancelling them costs $2$. The page therefore assumes convex functions that are nondecreasing and nonnegative on $[0,\infty)$.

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

## Remarks

The source's claims beyond the statement above. Because every splitting of the optimal flow into paths is optimal, established methods for splitting a flow into few paths can be used, such as the simple linear-time heuristic of repeatedly removing the heaviest path, a path from the sources to the sinks whose minimum flow on its arcs is maximum (Background, “Our contribution”; Abstract; Methods, “Decomposing the min-cost flow into few paths”).

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Background (“Our contribution”), Abstract, Methods, Problem 2 (UTEJC), construction of the offset network, Theorem 1 (with the definition of $x$ from $x^*$ just before it), section “Decomposing the min-cost flow into few paths”, <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
