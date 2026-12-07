# Nonbinary MAAF approximation from MAF and DFVS

This page is about approximating maximum acyclic agreement forests, and so the hybridization number, of two rooted phylogenetic trees that need not be binary. It asks how approximation algorithms for agreement forests and for directed feedback vertex sets can be combined to do this.

Let $T_1, T_2$ be rooted phylogenetic trees (not necessarily binary) on the same taxon set $X$, each with a root leaf $\rho$ attached above the original root. For $Y \subseteq X$, $T_i(Y)$ is the minimal subtree of $T_i$ that contains $Y$, and $T_i|Y$ is the minimal subtree spanning $Y$ with degree-2 vertices suppressed. A tree is a refinement of another tree if the second can be obtained from the first by contracting edges. Two trees have a common refinement if some tree is a refinement of both. An **agreement forest** is a partition $\mathcal F = \{F_\rho, F_1, \dots, F_m\}$ of $X \cup \{\rho\}$ such that:

1. for each component $F$, the trees $T_1|F$ and $T_2|F$ have a common refinement;
2. the subtrees $T_i(F)$, $F \in \mathcal F$, are edge-disjoint in $T_i$ for $i = 1,2$.

A **maximum agreement forest** (MAF) has the fewest components. Nonbinary MAF is the problem of finding an agreement forest that minimises $|\mathcal F| - 1$. An agreement forest is **acyclic** if the inheritance graph on components (an arc $F \to F'$ when, for some $i \in \{1,2\}$, the path in $T_i$ from the root of $T_i(F)$ to the root of $T_i(F')$ contains an edge of $T_i(F)$) is acyclic. Nonbinary MAAF is the problem of finding an acyclic agreement forest that minimises $|\mathcal F| - 1$. A maximum acyclic agreement forest (MAAF) of $T_1,T_2$ has $|\mathcal F| - 1$ equal to the hybridization number $h(T_1,T_2)$ (minimum number of reticulations in a network displaying refinements of both trees).

Directed Feedback Vertex Set (DFVS) is the problem of finding, in a directed graph, a smallest set of vertices whose removal leaves the graph acyclic. For a minimisation problem, a $c$-approximation is an algorithm that always returns a feasible solution whose objective value is at most $c$ times the optimum.

**Theorem.** If Nonbinary MAF has a $c$-approximation and Directed Feedback Vertex Set has a $d$-approximation, then Nonbinary MAAF, and hence the nonbinary hybridization number, has a $d(c+3)$-approximation.

## Expansion

Take any maximal agreement forest $\mathcal A$ and a maximum acyclic agreement forest $\mathcal M$. Processing the components of $\mathcal M$ bottom-up, a lowest unmarked component properly intersects at most three components of the current forest, so $\mathcal A$ can be split into an acyclic agreement forest with at most $|\mathcal A| + 3|\mathcal M|$ components; cycles in the inheritance graph are then broken by a directed feedback vertex set, multiplying by $d$.

## Sources

- Leo van Iersel, Steven Kelk, Nela Lekić, Leen Stougie, "Approximation algorithms for nonbinary agreement forests", arXiv (2012); SIAM Journal on Discrete Mathematics (2014). Theorem 2.1 (Section 2), proved in Section 3 (Theorem 3.4). <https://doi.org/10.48550/arXiv.1210.3211>. Published version: SIAM Journal on Discrete Mathematics 28(1) (2014), 49–66, <https://doi.org/10.1137/120903567>; locators above refer to the arXiv version.
