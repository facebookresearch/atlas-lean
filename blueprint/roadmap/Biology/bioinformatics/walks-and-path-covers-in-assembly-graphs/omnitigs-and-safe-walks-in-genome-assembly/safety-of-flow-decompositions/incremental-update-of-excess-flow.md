# Incremental update of excess flow

This page describes how the excess flow of a path in a flow graph changes when the path is extended by one edge at its start or at its end. Such one-edge updates let an algorithm scan the subpaths of a path cheaply, as in the enumeration of maximal safe paths for flow decompositions.

**Setting.** Let $G=(V,E)$ be a DAG with a positive flow $f(e)$ on every edge that is conserved at every vertex other than sources and sinks. For a vertex $u$, $f_{in}(u)$ and $f_{out}(u)$ are its total incoming and outgoing flow. The *excess flow* of a path $P=(u_1,\dots,u_k)$ is

$$f_P=f(u_1,u_2)-\sum_{\substack{u_i\in\{u_2,\dots,u_{k-1}\}\\ v\ne u_{i+1}}}f(u_i,v)=\sum_{i=1}^{k-1}f(u_i,u_{i+1})-\sum_{i=2}^{k-1}f_{out}(u_i).$$

By conservation of flow this equals the converging form $f(u_{k-1},u_k)-\sum_{u_i\in\{u_2,\dots,u_{k-1}\},\,v\ne u_{i-1}}f(v,u_i)=\sum_{i=1}^{k-1}f(u_i,u_{i+1})-\sum_{i=2}^{k-1}f_{in}(u_i)$.

**Lemma.** Prepending an edge $(u,v)$ to a path that starts at $v$ lowers its excess flow by $f_{in}(v)-f(u,v)$. Appending an edge $(u,v)$ to a path that ends at $u$ lowers it by $f_{out}(u)-f(u,v)$.

## Expansion

The lemma follows directly from the two summation forms of $f_P$.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372 (2022), Section 3, Lemma 1, <https://doi.org/10.48550/arXiv.2201.10372>.
