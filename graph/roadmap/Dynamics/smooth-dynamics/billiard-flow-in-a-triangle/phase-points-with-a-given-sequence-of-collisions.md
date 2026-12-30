# Phase points of a triangle with a given sequence of collisions up to a time

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the triangle with these vertices.
For $j \in \{0, 1, 2\}$ let $\rho_j$ be the reflection of $\mathbb{C}$ in the line through $v_j$ and $v_{j+1}$, and let the open side $j$ be the segment
between these points without its end points. Fix $t > 0$. For a finite sequence $s = (j_1, \dots, j_k)$ of side indices, $k \ge 0$, put
$g_i = \rho_{j_i} \circ \cdots \circ \rho_{j_1}$ for $0 \le i \le k$, so $g_0 = \mathrm{id}$. Let $g_s = g_k$, and let $\gamma_s$ be its linear part. Define

$$\Phi_s \colon \mathbb{C} \times S^1 \to \mathbb{C} \times S^1, \qquad \Phi_s(z, d) = (g_s(z + t d), \; \gamma_s(d)),$$

and let $U_s$ be the set of the $(z, d) \in Q \times S^1$ for which there are times $0 = \tau_0 < \tau_1 < \dots < \tau_k < \tau_{k+1} = t$ such that

- $g_{i-1}(z + \tau_i d)$ lies on the open side $j_i$, for $1 \le i \le k$;
- $g_i(z + \tau d) \in Q$ for $0 \le i \le k$ and $\tau_i < \tau < \tau_{i+1}$, and $g_k(z + t d) \in Q$.

**Theorem.**

1. The sets $U_s$ are open, and $U_s \cap U_{s'} = \emptyset$ for different sequences $s, s'$.
2. $\Phi_s$ is a homeomorphism that preserves the product of area and arc length on $\mathbb{C} \times S^1$.
3. Let $(z, d)$ have a [regular chain](billiard-chain-in-a-triangle.md) for which $t$ is not a collision time, and let $s$ be the sequence of the sides that
   it meets between the times $0$ and $t$. Then $(z, d) \in U_s$, and the [billiard map](billiard-maps-of-a-triangle.md) satisfies $B_t(z, d) = \Phi_s(z, d)$.

Consequently almost every point of $Q \times S^1$ lies in one of the countably many sets $U_s$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [Billiard maps and phase measure of a triangle](billiard-maps-of-a-triangle.md)

## Proof depends on

- [Product measure by horizontal sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md) and
  [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md), for item 2
- [An isometry preserves the measure of every image](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md),
  with the [normalisation](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md) that makes this measure the area in the plane, for item 2
- [Translation invariance of Lebesgue measure](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md),
  for the arc length under rotations of the circle in item 2
- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md), for item 3
- [Almost every phase point of a triangle has a regular billiard chain](existence-of-regular-chains.md), for the consequence
- [Flow law for the billiard maps of a triangle](flow-law-of-the-billiard-maps.md), item 2, for the consequence: almost no phase point has a collision at the time $t$

## Expansion

- Source check: look in the two books cited below for the description of the billiard flow by isometries on sets of phase points with the same collisions, and give the section and page.

## Sources

- Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005
  ([doi:10.1090/stml/030](https://doi.org/10.1090/stml/030)), for the unfolding of billiard trajectories in a polygon, as background.
- I. P. Cornfeld, S. V. Fomin and Ya. G. Sinai, *Ergodic Theory*, Grundlehren der mathematischen Wissenschaften 245, Springer, 1982, Chapter 6, for billiard flows, as background.
- The theorem is derived here.
