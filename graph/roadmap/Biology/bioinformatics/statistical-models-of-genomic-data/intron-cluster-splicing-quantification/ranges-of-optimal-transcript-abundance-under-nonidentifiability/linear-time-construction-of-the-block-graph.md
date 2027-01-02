# Linear-time construction of the block graph

Use the setting of the [block-graph reduction](block-graph-reduction-of-and-quantification-to-or-quantification.md): a DAG $G=(V,E)$ with source $S$ and sink $T$, edge sets $E_1,\dots,E_m\subseteq E$ with the well-ordering property, the filtering that discards the edges of the $E_i$ that lie on no good path, and the edge sets $B_1,\dots,B_{m+1}$ of the block graph.

The filtering and the construction of all $B_i$ take $O(|V|+|E|)$ time.

## Depends on

- [Block-graph reduction of AND-quantification to OR-quantification](block-graph-reduction-of-and-quantification-to-or-quantification.md), for the filtering and the sets $B_i$

## Proof depends on

- [Topological sort and Kosaraju SCC in O(n + m) word-RAM time](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/depth-first-search-applications-on-the-word-ram/linear-time-dfs-word-ram.md), for a topological order of $G$

## Expansion

The statement does not say how the edge sets $E_i$ are given and how the sets $B_i$ are returned, and this matters for the bound: when $G$ has a single edge $e$ and $E_1=\dots=E_m=\{e\}$, the well-ordering property holds, but a list of the $E_i$ has $m$ entries, while $|V|+|E|=3$. A good expansion first takes from the source the encoding of the input and the output and any further condition on the edge sets, and states the bound with them.

For the linear-time construction, a forward pass in topological order computes $s(v)$, the largest $i$ such that $v$ is reached through edges of $E_1,\dots,E_i$ in order, and a backward pass computes the analogous $t(v)$. An edge $(u,v)\in E_i$ is kept iff $s(u)=i-1$ and $t(v)=i+1$, and any other edge goes to $B_{t(v)}$ iff $s(u)+1=t(v)$.

## Sources

- H. Zheng, C. Ma, C. Kingsford, "Deriving ranges of optimal estimated transcript expression due to nonidentifiability", *Journal of Computational Biology* 29(2):121–139 (2022), Section 2.4.2 (Definitions 7–10, Lemmas 3–7), Section 2.4.3 (Lemma 8), <https://doi.org/10.1089/cmb.2021.0444>, PMCID PMC8892959.
