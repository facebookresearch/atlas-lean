# 7d-approximation for nonbinary MAAF

This page is about approximating maximum acyclic agreement forests, and so the hybridization number, of two rooted phylogenetic trees that need not be binary, when only an approximation algorithm for directed feedback vertex sets is given. It asks which factor follows from the constant-factor approximation for agreement forests.

Let $T_1, T_2$ be rooted phylogenetic trees (not necessarily binary) on the same taxon set $X$, each with a root leaf $\rho$ attached above the original root. For $Y \subseteq X$, $T_i(Y)$ is the minimal subtree of $T_i$ that contains $Y$, and $T_i|Y$ is the minimal subtree spanning $Y$ with degree-2 vertices suppressed. A tree is a refinement of another tree if the second can be obtained from the first by contracting edges. Two trees have a common refinement if some tree is a refinement of both. An **agreement forest** is a partition $\mathcal F = \{F_\rho, F_1, \dots, F_m\}$ of $X \cup \{\rho\}$ such that:

1. for each component $F$, the trees $T_1|F$ and $T_2|F$ have a common refinement;
2. the subtrees $T_i(F)$, $F \in \mathcal F$, are edge-disjoint in $T_i$ for $i = 1,2$.

A **maximum agreement forest** (MAF) has the fewest components. Nonbinary MAF is the problem of finding an agreement forest that minimises $|\mathcal F| - 1$. An agreement forest is **acyclic** if the inheritance graph on components (an arc $F \to F'$ when, for some $i \in \{1,2\}$, the path in $T_i$ from the root of $T_i(F)$ to the root of $T_i(F')$ contains an edge of $T_i(F)$) is acyclic. Nonbinary MAAF is the problem of finding an acyclic agreement forest that minimises $|\mathcal F| - 1$. A maximum acyclic agreement forest (MAAF) of $T_1,T_2$ has $|\mathcal F| - 1$ equal to the hybridization number $h(T_1,T_2)$ (minimum number of reticulations in a network displaying refinements of both trees).

Directed Feedback Vertex Set (DFVS) is the problem of finding, in a directed graph, a smallest set of vertices whose removal leaves the graph acyclic. For a minimisation problem, a $c$-approximation is an algorithm that always returns a feasible solution whose objective value is at most $c$ times the optimum. In the $d(c+3)$-approximation of Nonbinary MAAF, $c$ is the factor of the algorithm used for Nonbinary MAF and $d$ is the factor of the algorithm used for DFVS.

**Theorem.** If Directed Feedback Vertex Set has a $d$-approximation, then, taking the polynomial-time $4$-approximation for Nonbinary MAF in the $d(c+3)$-approximation of Nonbinary MAAF, with $c = 4$ this gives a $7d$-approximation for Nonbinary MAAF, and hence for the nonbinary hybridization number.

## Depends on

- [Nonbinary MAAF approximation from MAF and DFVS](nonbinary-maaf-approximation-from-maf-and-dfvs.md)
- [Polynomial 4-approximation for nonbinary MAF](polynomial-4-approximation-for-nonbinary-maf.md)

## Proof depends on

- [Nonbinary MAAF approximation from MAF and DFVS](nonbinary-maaf-approximation-from-maf-and-dfvs.md)
- [Polynomial 4-approximation for nonbinary MAF](polynomial-4-approximation-for-nonbinary-maf.md)

## Sources

- Leo van Iersel, Steven Kelk, Nela Lekić, Leen Stougie, "Approximation algorithms for nonbinary agreement forests", arXiv (2012); SIAM Journal on Discrete Mathematics (2014). Corollary 2.4 (Section 2). <https://doi.org/10.48550/arXiv.1210.3211>. Published version: SIAM Journal on Discrete Mathematics 28(1) (2014), 49–66, <https://doi.org/10.1137/120903567>; locators above refer to the arXiv version.
