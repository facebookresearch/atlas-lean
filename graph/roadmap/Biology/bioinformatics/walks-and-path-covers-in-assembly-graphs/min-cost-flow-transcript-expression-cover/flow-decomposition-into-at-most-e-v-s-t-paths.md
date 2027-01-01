# Flow decomposition into at most |E|-|V|+|S|+|T| paths

This page concerns flows on a directed acyclic graph with several sources and several sinks. The question is how many weighted source-to-sink paths always suffice to decompose such a flow, in terms of the numbers of arcs, nodes, sources and sinks of the graph.

**Setting.** Let $G = (V, E)$ be a directed acyclic graph (DAG) with a set $S$ of sources and a set $T$ of sinks. Let $|E|$, $|V|$, $|S|$ and $|T|$ be the numbers of arcs, nodes, sources and sinks. A flow on $G$ is a function $x$ that gives each arc $(u,v) \in E$ a value $x_{uv} \ge 0$, such that in-flow equals out-flow at every node of $V \setminus (S \cup T)$. The flow decomposes into $k$ paths when there are paths $P_1, \dots, P_k$ from $S$ to $T$ with weights $w_1, \dots, w_k > 0$, such that $x_{uv} = \sum_{i : (u,v) \in P_i} w_i$ for every $(u,v) \in E$.

**Theorem.** For a DAG $G$ with sources $S$ and sinks $T$, every flow on $G$ decomposes into at most $|E| - |V| + |S| + |T|$ paths.

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Methods, section "Decomposing the min-cost flow into few paths" (flows and their decompositions into paths, and the bound $|E| - |V| + 2$ for one source and one sink, credited to Vatinlen et al.), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638. The source supplies only these; the bound on this page, for several sources and sinks, is derived here.
