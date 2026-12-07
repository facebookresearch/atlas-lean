# Fixed-parameter algorithm for nonbinary MAF

This page is about solving the nonbinary maximum agreement forest problem exactly. Given two rooted phylogenetic trees that need not be binary, it asks how the running time of an exact algorithm can depend on the size of the optimum, so that only that size appears in the exponent.

Let $T_1, T_2$ be rooted phylogenetic trees (not necessarily binary) on the same taxon set $X$, $n = |X|$, each with a root leaf $\rho$ attached above the original root. For $Y \subseteq X$, $T_i(Y)$ is the minimal subtree of $T_i$ that contains $Y$, and $T_i|Y$ is the minimal subtree spanning $Y$ with degree-2 vertices suppressed. A tree is a refinement of another tree if the second can be obtained from the first by contracting edges. Two trees have a common refinement if some tree is a refinement of both. An **agreement forest** is a partition $\mathcal F = \{F_\rho, F_1, \dots, F_m\}$ of $X \cup \{\rho\}$ such that:

1. for each component $F$, the trees $T_1|F$ and $T_2|F$ have a common refinement;
2. the subtrees $T_i(F)$, $F \in \mathcal F$, are edge-disjoint in $T_i$ for $i = 1,2$.

A **maximum agreement forest** (MAF) has the fewest components. Nonbinary MAF is the problem of finding, for given $T_1, T_2$, an agreement forest that minimises $|\mathcal F| - 1$. Here $\mathrm{poly}(n)$ denotes a function bounded by a polynomial in $n$.

**Theorem.** Nonbinary MAF can be solved exactly in $O(4^k\,\mathrm{poly}(n))$ time, where $k$ is the number of components of a maximum agreement forest minus one.

## Expansion

The algorithm uses an iteration that picks an internal vertex of $T_1$ all of whose children are leaves. After some simple cases, it makes at most four edge cuts in the current forest of $T_2$, and at least one of these cuts is unavoidable for every maximum agreement forest. Branching on these candidate cuts gives a bounded-search-tree algorithm with branching factor $4$.

## Sources

- Leo van Iersel, Steven Kelk, Nela Lekić, Leen Stougie, "Approximation algorithms for nonbinary agreement forests", arXiv (2012); SIAM Journal on Discrete Mathematics (2014). Theorem 2.3 (Section 2), proved in Section 4.2. <https://doi.org/10.48550/arXiv.1210.3211>. Published version: SIAM Journal on Discrete Mathematics 28(1) (2014), 49–66, <https://doi.org/10.1137/120903567>; locators above refer to the arXiv version.
