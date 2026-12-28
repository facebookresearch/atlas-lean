# Simplicial partition and hyperplane crossing number

Let $P \subset \mathbb{R}^d$ be a finite point set. A *simplicial partition* of $P$ is a collection $\Pi = \{(P_1, \Delta_1), \dots, (P_m, \Delta_m)\}$ where $P = P_1 \sqcup \cdots \sqcup P_m$ is a partition of $P$ into nonempty subsets and each $\Delta_i \subset \mathbb{R}^d$ is a relatively open simplex containing $P_i$.

A hyperplane $H \subset \mathbb{R}^d$ *crosses* a simplex $\Delta_i$ if $H \cap \Delta_i \neq \emptyset$ and $\Delta_i \not\subseteq H$. The *crossing number* of $\Pi$ is the maximum number of simplices $\Delta_i$ crossed by any single hyperplane $H \subset \mathbb{R}^d$.

## Depends on

- [Relatively open simplex in $\mathbb{R}^d$](../../../Geometry/convex-geometry/combinatorial-convexity/relatively-open-simplex.md)
- [Hyperplane arrangement](../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md)

## Proof depends on

None.

## Sources

- J. Matoušek, "Efficient partition trees", *Discrete & Computational Geometry* 8(3) (1992), 315–334, Section 2.
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008, Chapter 16.
