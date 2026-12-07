# NP-completeness of maximum intersection matching

This page concerns the Maximum Intersection Matching Problem. Given two graphs on one vertex set, the task is to choose a perfect matching in each graph so that the two matchings share as many edges as possible. The question is the computational complexity of this problem, which is the source problem of a hardness reduction for weighted SCJ small parsimony.

**Setting.** Let $G_1$ and $G_2$ be two graphs on the same vertex set. A *perfect matching* of a graph is a set of its edges such that every vertex lies in exactly one edge of the set.

**Maximum Intersection Matching Problem.** Given $G_1$ and $G_2$, find a perfect matching $M_1$ in $G_1$ and a perfect matching $M_2$ in $G_2$ so that the number of edges common to both matchings, $|E(M_1) \cap E(M_2)|$, is maximized. In its decision version, an integer $k$ is also given, and the question is whether such $M_1$ and $M_2$ exist with at least $k$ common edges.

**Theorem.** NP-completeness of a Maximum Intersection Matching Problem: deciding, for two graphs $G_1$ and $G_2$ on the same vertex set and an integer $k$, whether there are perfect matchings $M_1$ of $G_1$ and $M_2$ of $G_2$ with at least $k$ common edges is NP-complete.

## Sources

- Nina Luhmann, Manuel Lafond, Annelyse Thévenin, Aïda Ouangraoua, Roland Wittler and Cedric Chauve, "The SCJ small parsimony problem for weighted gene adjacencies (Extended version)", arXiv:1603.08819 (2016), Section 2, Theorem 2, <https://doi.org/10.48550/arXiv.1603.08819>.
