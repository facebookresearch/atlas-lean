# Face and edge structure of the balanced minimum evolution polytope

Forcey, Keefe and Sands state as goals a more complete description of the edges of the balanced minimum evolution (BME) polytope and a complete characterization of its face structure; it is open whether there exists such a description of the facets and edges for every number of leaves $n$.

**Polytope.** For $n\ge 3$ leaves labeled $1,\dots,n$ and an unrooted binary tree $t$ on them, let $l_{ij}(t)$ be the number of internal (degree-3) vertices on the path from leaf $i$ to leaf $j$, and let $c(t)\in\mathbb{R}^{\binom n2}$ have coordinates $c_{ij}(t)=2^{-l_{ij}(t)}$ (Pauplin's coefficients). For a dissimilarity vector $d$, the BME tree minimizes $d\cdot c(t)$ over all binary trees, a linear program over the BME polytope

$$P_n=\operatorname{conv}\{c(t):\ t \text{ an unrooted binary tree on } \{1,\dots,n\}\},$$

whose vertices are exactly the $(2n-5)!!$ vectors $c(t)$. The source rescales to integer coordinates $x_{ij}(t)=2^{\,n-2-l_{ij}(t)}$.

**Question.** For every $n$, describe the faces of $P_n$: (a) characterize the pairs of trees $t\ne t'$ for which $\operatorname{conv}\{c(t),c(t')\}$ is an edge of $P_n$, and (b) give a complete description of the facets of $P_n$.

## What would settle it

A combinatorial criterion on pairs of trees equivalent to adjacency of their vertices in $P_n$, valid for all $n$; and a complete list of the facet-defining inequalities of $P_n$ (or of families of them, with proofs that the families are facets and that no other facets exist), valid for all $n$.

## Status

Status (as of 2026-12-12): Open problem as posed by Forcey, Keefe and Sands (2016, Section 3 "Edges, clade-faces and future goals"). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source writes: "one goal for further study of the BME polytope is a more complete description of its edges", and refers to "our stated desire to completely characterize the face structure of the BME polytope", adding: "since the problem is NP-hard, we doubt that a complete description of facets will be easy to find." Its Section 3 lists facet counts for small $n$ ($52$ facets for $n=5$ and $90262$ for $n=6$), and the paper and its sequel find several facet families (caterpillar, intersecting-cherry, cyclic-ordering and split facets). Haws, Hodge and Yoshida prove that every subtree-prune-regraft move between binary trees gives an edge of $P_n$ and describe clade-faces, which are smaller BME polytopes. Eickmeyer, Huggins, Pachter and Yoshida introduced the polytope in its present form.

## Depends on

- [Pauplin coefficient of a pair of leaves](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/pauplin-coeff.md)

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: "describe the faces" is not a yes/no claim until a candidate edge criterion and candidate facet families are fixed. Planned pages: (1) unrooted binary trees on $\{1,\dots,n\}$, the internal-vertex counts $l_{ij}(t)$, the Pauplin vectors $c(t)$ and the polytope $P_n$ with its edges and facets; (2) for a proposed combinatorial predicate on pairs of trees, the proposition that it holds exactly when the pair spans an edge of $P_n$ for every $n$; (3) for a proposed finite list of inequality families, the proposition that their tight faces are exactly the facets of $P_n$ for every $n$.

## Sources

- S. Forcey, L. Keefe, W. Sands, "Facets of the balanced minimal evolution polytope", *Journal of Mathematical Biology* 73(2) (2016), 447–468. <https://doi.org/10.1007/s00285-015-0957-1>; the quoted passages and the facet table are in Section 3 of arXiv:1501.05536v2. <https://arxiv.org/abs/1501.05536v2>
- S. Forcey, L. Keefe, W. Sands, "Split-facets for balanced minimal evolution polytopes and the permutoassociahedron", *Bulletin of Mathematical Biology* 79(5) (2017), 975–994. <https://doi.org/10.1007/s11538-017-0264-7>
- D. C. Haws, T. L. Hodge, R. Yoshida, "Optimality of the neighbor joining algorithm and faces of the balanced minimum evolution polytope", *Bulletin of Mathematical Biology* 73(11) (2011), 2627–2648. <https://doi.org/10.1007/s11538-011-9640-x>
- K. Eickmeyer, P. Huggins, L. Pachter, R. Yoshida, "On the optimality of the neighbor-joining algorithm", *Algorithms for Molecular Biology* 3 (2008), 5. <https://doi.org/10.1186/1748-7188-3-5>
