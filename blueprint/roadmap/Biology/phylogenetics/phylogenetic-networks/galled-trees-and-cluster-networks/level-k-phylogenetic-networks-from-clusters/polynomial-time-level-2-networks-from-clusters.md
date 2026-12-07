# Polynomial-time level-2 networks from clusters

This page concerns building a network of level at most 2 that represents a given set of clusters. The network is assembled from simple networks, one for each component of the incompatibility graph. The page asks how fast this construction can be done and when it succeeds.

Let $\mathcal{X}$ be a finite set of taxa. A **cluster** is a proper subset of $\mathcal{X}$. Two clusters $C_1, C_2$ are **compatible** if $C_1 \cap C_2 = \emptyset$, $C_1 \subseteq C_2$ or $C_2 \subseteq C_1$, and **incompatible** otherwise. For a set $\mathcal{C}$ of clusters, the **incompatibility graph** $IG(\mathcal{C})$ has vertex set $\mathcal{C}$ and an edge between every pair of incompatible clusters. A connected component of $IG(\mathcal{C})$ is **nontrivial** if it has more than one cluster. A set of taxa $X$ is **separated** by a set of clusters if some cluster of that set is incompatible with $X$.

A **rooted phylogenetic network** on $\mathcal{X}$ is a rooted acyclic digraph whose leaves are bijectively labelled by $\mathcal{X}$. Nodes of indegree at least $2$ are **reticulations**. A **biconnected component** is a maximal subgraph that cannot be disconnected by removing a single node. A **cut-edge** is an edge whose removal disconnects the network. The **reticulation number** of a subgraph is $\sum_v (\operatorname{indeg}(v) - 1)$ over its nodes of indegree at least $1$. A network has **level $k$** if every biconnected component has reticulation number at most $k$. A level-$k$ network is a **simple network of level at most $k$** if the head of each cut-edge is a leaf. A network $N$ **represents** a cluster $C$ (in the softwired sense) if some tree displayed by $N$, obtained by keeping exactly one incoming edge at every reticulation, has an edge whose descendant leaf set is $C$. $N$ represents $\mathcal{C}$ if it represents every cluster of $\mathcal{C}$.

The network for $\mathcal{C}$ is assembled as follows. For each nontrivial connected component $\mathcal{C}_i$ of $IG(\mathcal{C})$, let $\mathcal{X}_i$ be the union of its clusters. In every cluster of $\mathcal{C}_i$, replace the elements of each maximal subset $X \subset \mathcal{X}_i$ not separated by $\mathcal{C}_i$ by a single new taxon $X$, which gives $\mathcal{C}_i'$. Build a simple network $N_i$ of level at most $k$ representing $\mathcal{C}_i'$. These $N_i$ are **the simple networks**. Let $\mathcal{C}^*$, the remaining compatible clusters, be obtained from $\mathcal{C}$ by removing the clusters of each $\mathcal{C}_i$ and adding $\mathcal{X}_i$ and each maximal subset of $\mathcal{X}_i$ not separated by $\mathcal{C}_i$. Let $T$ be the unique tree on $\mathcal{X}$ representing exactly $\mathcal{C}^*$. Graft each $N_i$ into $T$: delete the edges leaving the lowest common ancestor $v_i$ of $\mathcal{X}_i$ in $T$ (the lowest node of $T$ from which all leaves of $\mathcal{X}_i$ descend), identify the root of $N_i$ with $v_i$, and identify each leaf of $N_i$ labelled $X$ with the lowest common ancestor in $T$ of the leaves labelled by elements of $X$.

**Theorem.** For $k \le 2$ the simple networks can be found in polynomial time, so a level-$2$ network representing $\mathcal{C}$ is constructed in polynomial time whenever one exists.

## Depends on

- [Compatible clusters are nested or disjoint](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/compatible-iff-nested-or-disjoint.md)

## Proof depends on

- [Level-k decomposition theorem for clusters](level-k-decomposition-theorem-for-clusters.md)

## Expansion

Given a level-$k$ network $N$ for $\mathcal{C}$, restrict it to the taxa of each connected component $\mathcal{C}_i$, collapsing each maximal unseparated taxon set to one leaf and tidying degree-two and dangling nodes. The result is a simple network of level at most $k$ that still represents the collapsed clusters, because restriction cannot increase the reticulation number of a biconnected component.

## Sources

- L. van Iersel, S. Kelk, R. Rupp, D. Huson, "Phylogenetic networks do not need to be complex: using fewer reticulations to represent conflicting clusters", Bioinformatics 26(12) (2010) i124–i131, Section 4, Theorem 2, <https://doi.org/10.1093/bioinformatics/btq202>, PMCID PMC2881387.
