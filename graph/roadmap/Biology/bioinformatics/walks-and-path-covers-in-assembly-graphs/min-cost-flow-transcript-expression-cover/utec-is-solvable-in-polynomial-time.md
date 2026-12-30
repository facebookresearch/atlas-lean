# UTEC is solvable in polynomial time

This page concerns the computational complexity of the unannotated transcript expression cover problem UTEC. UTEC fits weighted source-to-sink paths to the node and arc coverages of a splicing graph under convex penalties. The question is whether an optimal tuple of paths with expression levels can be computed efficiently.

**Setting.** A splicing graph is a directed acyclic graph $G = (V, E)$ whose nodes are exon segments and whose arcs are observed splice junctions, with nonnegative coverages $\mathrm{cov}(v)$ and $\mathrm{cov}(u,v)$, a set $S$ of sources and a set $T$ of sinks. For every node and arc let $f_v, f_{uv} : [0, \infty) \to [0,\infty)$ be convex nondecreasing penalties of the absolute deviation (for instance $f(x) = x$, $f(x) = x^2$, or $f(x) = x/\mathrm{cov}$). The source assumes convex cost functions $f_v, f_{uv} : \mathbb{R} \to \mathbb{R}$ (Background, “Our contribution”). Its argument that a minimum-cost flow on the offset network has at most one nonzero offset $x^*_{uv}, x^*_{vu}$ per arc, since cancelling both by their minimum lowers the cost, needs $f_{uv}$ to be nondecreasing on $[0,\infty)$: for $f(x) = (x-1)^2$, offsets $x^*_{uv} = x^*_{vu} = 1$ cost $0$, while cancelling them costs $2$. The page therefore assumes convex functions that are nondecreasing and nonnegative on $[0,\infty)$.

**Unannotated transcript expression cover (UTEC).** Find a finite tuple $\mathcal P$ of paths from $S$ to $T$ and expression levels $e(P) \ge 0$ minimizing

$$\sum_{v \in V} f_v\Big(\Big|\mathrm{cov}(v) - \sum_{P \ni v} e(P)\Big|\Big) + \sum_{(u,v) \in E} f_{uv}\Big(\Big|\mathrm{cov}(u,v) - \sum_{P \ni (u,v)} e(P)\Big|\Big),$$

where $\sum_{P \ni v}$ and $\sum_{P \ni (u,v)}$ run over the paths of $\mathcal P$ through the node $v$ and through the arc $(u,v)$.

**Convex-cost minimum-cost flow.** A flow network is a directed graph with a capacity on each arc and a supply $q_w$ at each node $w$, where the supplies sum to zero. A flow on it gives each arc a value $x$ with $0 \le x \le$ capacity, such that out-flow minus in-flow $= q_w$ at each node $w$. Each arc also has a convex cost function. The convex-cost minimum-cost flow problem asks for a flow that minimizes the sum, over all arcs, of the arc's cost at its flow value.

The method passes through UTEJC, the arc-only variant of UTEC that drops the node terms. UTEJC is solved on the graph in which each node $v$ is replaced by an arc $(v_{\mathrm{in}}, v_{\mathrm{out}})$ with coverage $\mathrm{cov}(v)$ and penalty $f_v$, and each arc $(u,v)$ by $(u_{\mathrm{out}}, v_{\mathrm{in}})$. It then uses a flow network on that graph whose arc costs are the penalties.

**Theorem.** UTEC is solvable in polynomial time by convex-cost minimum-cost flow.

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Background (“Our contribution”), Methods, section "The reduction to a min-cost flow problem" (Problem 1 (UTEC) solved through Problem 2 (UTEJC), Lemma 1 and Theorem 1), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
