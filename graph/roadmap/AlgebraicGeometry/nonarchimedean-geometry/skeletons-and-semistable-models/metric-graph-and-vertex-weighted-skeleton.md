# Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)

A compact metric graph $\Gamma$ is the geometric realization of a finite connected edge-weighted multigraph $(G, \ell)$ up to subdivision; attaching finitely many infinite legs $[0, \infty)$ and a finitely supported genus function $g : \Gamma \to \mathbb{Z}_{\ge 0}$ yields a vertex-weighted metric graph.

Let $G = (V, E, \ell)$ be a finite connected multigraph with strictly positive edge lengths $\ell : E \to \mathbb{R}_{>0}$. Its **geometric realization** $\Gamma_0$ is the compact connected path-metric space obtained by gluing closed real intervals $[0, \ell(e)]$ for each $e \in E$ along their endpoints according to the incidence of $G$, endowed with the shortest-path metric. A space isometric to such a realization is a **compact metric graph**; a **model** of $\Gamma_0$ is any choice of finite nonempty vertex set $V(\Gamma_0) \subset \Gamma_0$ containing all points of valence $\neq 2$ (nonempty even when $\Gamma_0$ is a circle).

More generally, a **metric graph with legs** $\Gamma$ is obtained from a compact metric graph core $\Gamma_0$ by attaching finitely many half-open rays (legs) $[0, \infty)$ at points of $\Gamma_0$ (so $\Gamma$ is non-compact whenever the set of legs is nonempty). A **vertex-weighted metric graph** is a pair $(\Gamma, g)$ where $g : \Gamma \to \mathbb{Z}_{\ge 0}$ has finite support inside $\Gamma_0$. Its **first Betti number** $b_1(\Gamma) = |E| - |V| + 1$ is computed from the bounded edges $E$ and vertices $V$ of any model of $\Gamma_0$ (independent of subdivision and legs), and its **total genus** is

$$g(\Gamma, g) = b_1(\Gamma) + \sum_{x \in \Gamma_0} g(x).$$

## Sources

- Matthew Baker, *Specialization of linear systems from curves to graphs*, Algebra & Number Theory 2 (2008), no. 6, 613–653 ([doi:10.2140/ant.2008.2.613](https://doi.org/10.2140/ant.2008.2.613)), Section 1, pp. 616–618.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 3.1, pp. 72–73.
