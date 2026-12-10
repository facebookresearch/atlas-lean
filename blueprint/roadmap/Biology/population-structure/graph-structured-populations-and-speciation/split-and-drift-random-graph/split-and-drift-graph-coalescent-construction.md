# Split-and-drift graph coalescent construction

This page answers how the split-and-drift random graph can be built backward in time. The construction uses the genealogy of the vertices and random edge-removal marks placed on the ancestral lineages of pairs of vertices.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$.

**Notation.** A Kingman coalescent $(K_t)_{t \ge 0}$ on $V$ is a process with values in the partitions of $V$. It starts from the partition of $V$ into singletons, and each pair of blocks merges into one block at rate $1$, so with $k$ blocks the next merger comes at rate $\binom k2$. Write $\pi_t(i)$ for the block of $K_t$ that contains the vertex $i$, and $T_{\{ij\}} = \inf\{t \ge 0 : \pi_t(i) = \pi_t(j)\}$ for the coalescence time of the pair $\{i,j\}$ of distinct vertices. The genealogy of pairs is the set $\mathcal{G}$ of all points $(t,\{\pi_t(i),\pi_t(j)\})$ with $\{i,j\}$ a pair of distinct vertices and $0 \le t < T_{\{ij\}}$. A Poisson process of intensity $r_n$ on $\mathcal{G}$ puts points at rate $r_n$ per unit of time along each branch of $\mathcal{G}$, independently on disjoint pieces of branches.

**Proposition.** Let $(K_t)$ be a Kingman coalescent on $V$ with blocks $\pi_t(i)$, let the lineage of a pair $\{i,j\}$ be $\{(t,\{\pi_t(i),\pi_t(j)\}) : t < T_{\{ij\}}\}$ up to the coalescence time $T_{\{ij\}}$, and put a Poisson process of intensity $r_n$ on the genealogy of pairs (lineages that have merged share their points). Then $G_{n,r_n}$ has the law of the graph whose edges are the pairs whose lineage received no point.

## Depends on

- [Kingman's coalescent](../../../coalescent-theory/coalescents/merger-rate-dirac-zero.md)
- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Kingman's coalescent](../../../coalescent-theory/coalescents/merger-rate-dirac-zero.md)

## Expansion

Backward in time, the replacement of $j$ by a copy of $i$ is a coalescence of their ancestral lineages, so the genealogy of vertices is that of a Moran model, and after rescaling a Kingman coalescent; $\{i,j\}$ is an edge iff no edge-removal event hit the ancestral pair before the two lineages merged.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 2 (the proposition constructing the graph from a Kingman coalescent and its genealogy of pairs), <https://doi.org/10.48550/arXiv.1706.01015>.
