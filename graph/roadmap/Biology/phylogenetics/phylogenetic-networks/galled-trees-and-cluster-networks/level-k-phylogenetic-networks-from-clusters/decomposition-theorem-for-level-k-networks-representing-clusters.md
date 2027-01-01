# Decomposition theorem for level-k networks representing clusters

Let $\mathcal{X}$ be a finite set of taxa and $k$ a nonnegative integer. A **cluster** is a proper subset of $\mathcal{X}$; two clusters $C_1, C_2$ are **compatible** if $C_1 \cap C_2 = \emptyset$, $C_1 \subseteq C_2$ or $C_2 \subseteq C_1$, and **incompatible** otherwise. For a set $\mathcal{C}$ of clusters, the **incompatibility graph** $IG(\mathcal{C})$ has vertex set $\mathcal{C}$ and an edge between every pair of incompatible clusters. Neither $\mathcal{C}$ nor its members are required to be nonempty.

A **rooted phylogenetic network** on $\mathcal{X}$ is a finite rooted acyclic digraph whose leaves are bijectively labelled by $\mathcal{X}$; nodes of indegree at least $2$ are **reticulations**. The **reticulation number** of a subgraph is $\sum_v (\operatorname{indeg}(v) - 1)$ over its nodes of indegree at least $1$, counting only edges of the subgraph. A network has **level $k$** if every biconnected component of its underlying undirected graph has reticulation number at most $k$. Each bridge forms a component on its two endpoints.

A network $N$ **represents** a cluster $C$ (in the softwired sense) if some tree displayed by $N$, obtained by keeping exactly one incoming edge at every reticulation, has an edge whose descendant leaves labelled by $\mathcal{X}$ have label set $C$. The network represents $\mathcal{C}$ if it represents every cluster of $\mathcal{C}$. The displayed tree may depend on the cluster.

The network satisfies the **decomposition property** with respect to $\mathcal{C}$ if there is a choice of such an edge $\epsilon(C)$ for each $C \in \mathcal{C}$ such that for all $C_1, C_2 \in \mathcal{C}$, the edges $\epsilon(C_1)$ and $\epsilon(C_2)$ lie in the same biconnected component of $N$ if and only if $C_1$ and $C_2$ lie in the same connected component of $IG(\mathcal{C})$.

**Theorem.** If some level-$k$ network represents $\mathcal{C}$, then some level-$k$ network represents $\mathcal{C}$ and satisfies the decomposition property with respect to $\mathcal{C}$.

## Remarks

The source's claims beyond the statement above. See van Iersel et al., Sections 3–4 (not read; unverified).

The analogous statement with "network with $k$ reticulations" in place of "level-$k$ network" is false.

**Corollary.** A minimum-level network for $\mathcal{C}$ can be assembled by building, for each nontrivial connected component $\mathcal{C}_i$ of $IG(\mathcal{C})$ (after collapsing maximal taxon sets not separated by $\mathcal{C}_i$), a simple network of level at most $k$, and grafting these into the unique tree representing the remaining compatible clusters. For $k \le 2$ the simple networks can be found in polynomial time. A level-$2$ network representing $\mathcal{C}$ can be constructed in polynomial time whenever one exists.

## Sources

- L. van Iersel, S. Kelk, R. Rupp, D. Huson, "Phylogenetic networks do not need to be complex: using fewer reticulations to represent conflicting clusters", Bioinformatics 26(12) (2010) i124–i131, Section 2 (definitions), Section 3 (Theorem 1 and the four-step decomposition), Section 4 (Lemmas 1–2 and Theorem 2), <https://doi.org/10.1093/bioinformatics/btq202>, PMCID PMC2881387.
