# Baker's theorem: shifting-technique PTAS for NP-hard optimization on planar graphs

Fundamental $\mathsf{NP}$-hard graph optimization problems—including Maximum Independent Set, Minimum Vertex Cover, and Minimum Dominating Set—admit linear-time polynomial-time approximation schemes on planar graphs via outerplanarity-level decomposition into $k$-outerplanar subgraphs.

**Theorem (Baker, 1994).** Let $G = (V, E)$ be an $n$-vertex planar graph (with optional nonnegative vertex weights) and let $k \ge 1$ be an integer. There exist deterministic algorithms running in time $O(8^k k n)$ for Maximum Independent Set and Minimum Vertex Cover, and $O(8^{3k} k n)$ (exponential in $k$, linear in $n$) for Minimum Dominating Set, that compute:

1. an independent set of weight at least $\frac{k}{k+1} \mathrm{OPT}_{\mathrm{IS}}(G)$;
2. a vertex cover of weight at most $\frac{k+1}{k} \mathrm{OPT}_{\mathrm{VC}}(G)$;
3. a dominating set of weight at most $\frac{k+1}{k} \mathrm{OPT}_{\mathrm{DS}}(G)$.

Setting $k = \lceil 1/\varepsilon \rceil$ yields a linear-time $(1 \pm \varepsilon)$-PTAS for every fixed $\varepsilon > 0$.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Max Indep Weight](../../../GraphTheory/independence-and-domination/vertex-covers/max-indep-weight.md)
- [Min Vertex Cover Weight](../../../GraphTheory/independence-and-domination/vertex-covers/min-vertex-cover-weight.md)
- [Domination number](../../../GraphTheory/independence-and-domination/dominating-sets/domination-number.md)

## Proof depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Nice tree decompositions](../../dynamic-programming/tree-decomposition-dynamic-programming/nice-tree-decomposition.md)
- [Maximum-weight independent set over a tree decomposition](../../dynamic-programming/tree-decomposition-dynamic-programming/max-weight-independent-set-treewidth.md)

## Expansion

Formalize outerplanar and $k$-outerplanar planar embeddings (layering vertices by face-incidence depth from the unbounded face) and prove that every $k$-outerplanar graph has treewidth at most $3k - 1$ (or Baker's direct dynamic programming over nested $k$-outerplanar slice decompositions). Fix $k \ge 1$; edges join vertices of the same or of consecutive levels. For Independent Set and each residue $i \in \{0, \dots, k\}$, delete the vertices at outerplanarity levels $\equiv i \pmod{k+1}$, decomposing $G$ into disjoint $k$-outerplanar components solved exactly by DP; by averaging over $i \in \{0, \dots, k\}$, at least one residue loses at most a $1/(k+1)$ fraction of an optimal solution. For Vertex Cover let the strips overlap instead: for each residue $i \in \{0, \dots, k-1\}$ solve exactly on every strip of $k+1$ consecutive levels that runs from one level $\equiv i \pmod k$ to the next, and take the union. It covers every edge, and an optimal cover is counted twice only on the levels $\equiv i$, so for some $i$ the union has weight at most $(1 + 1/k)\,\mathrm{OPT}_{\mathrm{VC}}(G)$. (Including whole levels would not do: one level can weigh more than an optimal cover.) For Dominating Set divide the levels into blocks of $2k$ consecutive levels, and find for each block a lightest set, in the block and the one level before and after it, that dominates the block. An optimal set is counted twice only on the first and the last level of each block, so for some position of the blocks the union has weight at most $(1 + 1/k)\,\mathrm{OPT}_{\mathrm{DS}}(G)$. The strips are $(k+1)$- and $(2k+2)$-outerplanar, and the DP is exponential in $k$ and linear in $n$.

## Sources

- B. S. Baker, "Approximation algorithms for NP-complete problems on planar graphs", *Journal of the ACM* 41(1) (1994), 153–180, Sections 2–3 (conference version: *FOCS 1983*, 265–273).
