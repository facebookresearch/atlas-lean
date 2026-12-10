# Log k log log k approximation for nonbinary MAAF

This page is about approximating maximum acyclic agreement forests of two rooted phylogenetic trees that need not be binary in polynomial time, with no assumption on other problems. It asks which factor, as a function of the optimum, follows from the best known approximation for directed feedback vertex sets.

Let $T_1, T_2$ be rooted phylogenetic trees (not necessarily binary) on the same taxon set $X$, each with a root leaf $\rho$ attached above the original root. For $Y \subseteq X$, $T_i(Y)$ is the minimal subtree of $T_i$ that contains $Y$, and $T_i|Y$ is the minimal subtree spanning $Y$ with degree-2 vertices suppressed. A tree is a refinement of another tree if the second can be obtained from the first by contracting edges. Two trees have a common refinement if some tree is a refinement of both. An **agreement forest** is a partition $\mathcal F = \{F_\rho, F_1, \dots, F_m\}$ of $X \cup \{\rho\}$ such that:

1. for each component $F$, the trees $T_1|F$ and $T_2|F$ have a common refinement;
2. the subtrees $T_i(F)$, $F \in \mathcal F$, are edge-disjoint in $T_i$ for $i = 1,2$.

An agreement forest is **acyclic** if the inheritance graph on components (an arc $F \to F'$ when, for some $i \in \{1,2\}$, the path in $T_i$ from the root of $T_i(F)$ to the root of $T_i(F')$ contains an edge of $T_i(F)$) is acyclic. A maximum acyclic agreement forest (MAAF) is an acyclic agreement forest with the fewest components. Nonbinary MAAF is the problem of finding an acyclic agreement forest that minimises $|\mathcal F| - 1$. Here the optimum is the number of components of a maximum acyclic agreement forest, so $k$ is that number minus one.

Directed Feedback Vertex Set (DFVS) is the problem of finding, in a directed graph, a smallest set of vertices whose removal leaves the graph acyclic. In weighted DFVS each vertex has a nonnegative weight and the objective is the total weight of the chosen set. The best directed feedback vertex set approximation used here is the polynomial-time $O(\log\tau\log\log\tau)$-approximation for weighted DFVS from the literature, with $\tau$ the weight of a minimum feedback vertex set. For a minimisation problem, an $f$-approximation is an algorithm that always returns a feasible solution whose objective value is at most $f$ times the optimum, and $O(\log k \log\log k)$ means a factor at most a constant times $\log k \log\log k$.

**Theorem.** There is, using the best directed feedback vertex set approximation, a polynomial-time $O(\log k \log\log k)$-approximation for nonbinary MAAF, with $k$ the optimum minus one.

## Depends on

- [Nonbinary MAAF approximation from MAF and DFVS](nonbinary-maaf-approximation-from-maf-and-dfvs.md)

## Proof depends on

- [7d-approximation for nonbinary MAAF](7d-approximation-for-nonbinary-maaf.md)
- [Nonbinary MAAF approximation from MAF and DFVS](nonbinary-maaf-approximation-from-maf-and-dfvs.md)

## Sources

- Leo van Iersel, Steven Kelk, Nela Lekić, Leen Stougie, "Approximation algorithms for nonbinary agreement forests", arXiv (2012); SIAM Journal on Discrete Mathematics (2014). Corollary 2.5 (Section 2). <https://doi.org/10.48550/arXiv.1210.3211>. Published version: SIAM Journal on Discrete Mathematics 28(1) (2014), 49–66, <https://doi.org/10.1137/120903567>; locators above refer to the arXiv version.
