# Decomposing a DAG flow into at most |E| paths

This page concerns flows on a directed acyclic graph with given sources and sinks, such as the flow read off an optimal offset flow when transcript expression is estimated. The question is how many weighted source-to-sink paths are needed to write such a flow as a sum of paths, and how fast such paths can be found.

**Setting.** Let $G = (V, E)$ be a directed acyclic graph with a set $S$ of sources and a set $T$ of sinks, and let $|V|$ and $|E|$ be its numbers of nodes and arcs. A flow on $G$ is a function $x$ that gives each arc $(u,v) \in E$ a value $x_{uv} \ge 0$, such that in-flow equals out-flow at every node of $V \setminus (S \cup T)$. A decomposition of $x$ into weighted source-to-sink paths is a finite family of paths $P_1, \dots, P_k$ from $S$ to $T$ with weights $w_1, \dots, w_k > 0$, such that $x_{uv} = \sum_{i : (u,v) \in P_i} w_i$ for every $(u,v) \in E$. Its number of paths is $k$.

**Theorem.** For a flow $x$ on $G$, a decomposition into at most $|E|$ paths can be found in $O(|V|\,|E|)$ time.

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Methods, section "From a flow to a set of paths" (stated as a well-known result of classical network flow theory), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
