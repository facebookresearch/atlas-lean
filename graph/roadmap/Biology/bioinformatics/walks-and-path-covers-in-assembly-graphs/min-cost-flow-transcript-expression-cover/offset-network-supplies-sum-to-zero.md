# Offset network supplies sum to zero

This page concerns the offset network. It is a flow network built from a splicing graph with arc coverages, and it models how far the explained expression on each arc departs from the measured coverage. The question is whether the node supplies of this network balance, as a flow network requires.

**Setting.** A splicing graph is a directed acyclic graph $G = (V, E)$ whose nodes are exon segments and whose arcs are observed splice junctions, with nonnegative arc coverages $\mathrm{cov}(u,v)$, a set $S$ of sources and a set $T$ of sinks. For every arc let $f_{uv} : [0, \infty) \to [0,\infty)$ be a convex nondecreasing penalty of the absolute deviation. The source assumes convex cost functions $f_v, f_{uv} : \mathbb{R} \to \mathbb{R}$ (Background, “Our contribution”); the page assumes convex functions that are nondecreasing and nonnegative on $[0,\infty)$, which the reduction of UTEJC to a minimum-cost flow needs. A flow network is a directed graph with a capacity on each arc and a supply $q_w$ at each node $w$, where the supplies sum to zero. A flow on it gives each arc a value $x$ with $0 \le x \le$ capacity, such that out-flow minus in-flow $= q_w$ at each node $w$.

**Offset network.** For $G$ build a network $N^*$:

1. keep every arc $(u,v) \in E$ with infinite capacity and cost $f_{uv}$, and add the reverse arc $(v,u)$ with capacity $\mathrm{cov}(u,v)$ and cost $f_{uv}$;
2. add a super-source $s_0$ and super-sink $t_0$, arcs $(s_0, s)$ for $s \in S$, $(t, t_0)$ for $t \in T$ and $(t_0, s_0)$, all of infinite capacity and zero cost;
3. for each $v \in V$ let $d_v = \sum_{w} \mathrm{cov}(v,w) - \sum_{u} \mathrm{cov}(u,v)$; if $d_v > 0$ add an arc $(v, t^*)$ of capacity $d_v$ and zero cost, if $d_v < 0$ add an arc $(s^*, v)$ of capacity $-d_v$ and zero cost; give all original nodes supply $0$ and set the supplies of $s^*$ and $t^*$ to $-\sum_{d_v<0} d_v$ and $-\sum_{d_v > 0} d_v$ respectively, so these arcs must be saturated.

The nodes $s_0$ and $t_0$ have supply $0$.

**Lemma.** The supplies of $N^*$ sum to zero, so $N^*$ is a flow network (because $\sum_v d_v = \sum_{(u,v)\in E}\mathrm{cov}(u,v) - \sum_{(u,v)\in E}\mathrm{cov}(u,v) = 0$).

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Background (“Our contribution”), Methods, Lemma 1 (with the construction of the offset network before it), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
