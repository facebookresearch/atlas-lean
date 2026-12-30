# Minimum flow decomposition is strongly NP-hard

This page concerns parsimonious flow decomposition. The goal is to write a flow on a directed acyclic graph as a sum of weighted source-to-sink paths with as few paths as possible, as when RNA-Seq coverage is explained by few transcripts. The question is how hard this minimization is.

**Setting.** Let $G = (V, E)$ be a directed acyclic graph (DAG) with a set $S$ of sources and a set $T$ of sinks. A flow on $G$ is a function $x$ that gives each arc $(u,v) \in E$ a value $x_{uv} \ge 0$, such that in-flow equals out-flow at every node of $V \setminus (S \cup T)$. A flow decomposition of $x$ is a finite family of paths $P_1, \dots, P_k$ from $S$ to $T$ with weights $w_1, \dots, w_k > 0$, such that $x_{uv} = \sum_{i : (u,v) \in P_i} w_i$ for every $(u,v) \in E$. Its number of paths is $k$. A problem is NP-hard in the strong sense when it stays NP-hard even if all numbers in the input are bounded by a polynomial in the input size.

**Theorem.** Minimizing the number of paths in a flow decomposition is NP-hard in the strong sense even on DAGs.

## Sources

- A. I. Tomescu, A. Kuosmanen, R. Rizzi, V. Mäkinen, "A novel min-cost flow method for estimating transcript expression with RNA-Seq", BMC Bioinformatics (2013), Methods, section "Decomposing the min-cost flow into few paths" (credited to Vatinlen et al. and Hartman et al.), <https://doi.org/10.1186/1471-2105-14-S5-S15>, PMCID PMC3622638.
