# Locally constant sheaf on a topological space

Let $X$ be a topological space and $\mathcal E$ a presentable $\infty$-category. Use the ordinary sheaf category $\operatorname{Sh}(X;\mathcal E)$, for open-cover descent on the poset of open subsets of $X$. For $e\in\mathcal E$, the constant sheaf on $U\subseteq X$ with value $e$ is the ordinary sheafification of the constant presheaf of value $e$ on the open subsets of $U$.

A sheaf $F\in\operatorname{Sh}(X;\mathcal E)$ is *locally constant* if there is an open cover $\{U_i\}$ of $X$ such that for every $i$, $F|_{U_i}$ is equivalent to a constant sheaf on $U_i$. The coefficient object may vary with $i$. Write $\operatorname{LC}(X;\mathcal E)$ for the full subcategory on these objects. This definition uses ordinary sheafification, not hypercompletion and not an equivalence tested only on stalks.

## Depends on

- [Grothendieck topologies](../../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md), for the open-cover site convention.

## Sources

- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*The homotopy-invariance of constructible sheaves*](https://doi.org/10.4310/hha.2023.v25.n2.a6), Homology Homotopy Appl. 25(2) (2023), 97–128, Notations 1.1 and 1.5, Notation 1.16 and Definition 1.17.1–2 with the relative base a point.
- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*Exodromy beyond conicality*](https://doi.org/10.1112/topo.70091), J. Topol. 19 (2026), Definition 1.3.4 and Example 1.3.6, for the open-cover test in the ordinary sheaf category.
