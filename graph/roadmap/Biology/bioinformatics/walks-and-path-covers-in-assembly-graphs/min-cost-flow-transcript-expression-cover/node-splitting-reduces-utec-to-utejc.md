# Node splitting reduces UTEC to UTEJC

This page relates two ways of fitting weighted transcript paths to the coverages of a splicing graph. UTEC fits node and arc coverages, and UTEJC, its arc-only variant, fits arc coverages only. The question is how a graph transformation that turns every node into an arc carries the optimal solutions of one problem to the other.

**Setting.** A splicing graph is a directed acyclic graph $G = (V, E)$ whose nodes are exon segments and whose arcs are observed splice junctions, with nonnegative coverages $\mathrm{cov}(v)$ and $\mathrm{cov}(u,v)$, a set $S$ of sources and a set $T$ of sinks. For every node and arc let $f_v, f_{uv} : [0, \infty) \to [0,\infty)$ be convex nondecreasing penalties of the absolute deviation (for instance $f(x) = x$, $f(x) = x^2$, or $f(x) = x/\mathrm{cov}$). The source assumes convex cost functions $f_v, f_{uv} : \mathbb{R} \to \mathbb{R}$ (Background, “Our contribution”); the page assumes convex functions that are nondecreasing and nonnegative on $[0,\infty)$, which the reduction of UTEJC to a minimum-cost flow needs.

**Unannotated transcript expression cover (UTEC).** Find a finite tuple $\mathcal P$ of paths from $S$ to $T$ and expression levels $e(P) \ge 0$ minimizing

$$\sum_{v \in V} f_v\Big(\Big|\mathrm{cov}(v) - \sum_{P \ni v} e(P)\Big|\Big) + \sum_{(u,v) \in E} f_{uv}\Big(\Big|\mathrm{cov}(u,v) - \sum_{P \ni (u,v)} e(P)\Big|\Big),$$

where $\sum_{P \ni v}$ and $\sum_{P \ni (u,v)}$ run over the paths of $\mathcal P$ through the node $v$ and through the arc $(u,v)$.

**Unannotated transcript expression junction cover (UTEJC).** The arc-only variant (UTEJC) drops the node terms. On a DAG with arc coverages, arc penalties, sources and sinks, it asks for a finite tuple $\mathcal P$ of source-to-sink paths and expression levels $e(P) \ge 0$ minimizing

$$\sum_{(u,v) \in E} f_{uv}\Big(\Big|\mathrm{cov}(u,v) - \sum_{P \ni (u,v)} e(P)\Big|\Big).$$

For a node $v$ of $G$, $v_{\mathrm{in}}$ and $v_{\mathrm{out}}$ denote two new nodes. In the new graph below, the sources are the nodes $s_{\mathrm{in}}$ with $s \in S$, and the sinks are the nodes $t_{\mathrm{out}}$ with $t \in T$. Each arc $(u_{\mathrm{out}}, v_{\mathrm{in}})$ keeps the coverage $\mathrm{cov}(u,v)$ and the penalty $f_{uv}$.

**Lemma.** Replacing each node $v$ by an arc $(v_{\mathrm{in}}, v_{\mathrm{out}})$ with coverage $\mathrm{cov}(v)$ and penalty $f_v$, and each arc $(u,v)$ by $(u_{\mathrm{out}}, v_{\mathrm{in}})$, puts the optimal solutions of UTEC on $G$ in bijection with those of UTEJC on the new graph.

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Background (“Our contribution”), Methods, section "The reduction to a min-cost flow problem" (transformation of Problem 1 (UTEC) into Problem 2 (UTEJC)), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
