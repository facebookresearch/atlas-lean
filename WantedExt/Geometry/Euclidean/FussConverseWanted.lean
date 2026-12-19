/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Geometry.Euclidean.PitotTheorem

/-!
# The converse of Fuss's theorem and the quadrilateral porism

Fuss's radius relation is sufficient for a bicentric quadrilateral for strictly nested circles.
The quadrilateral case of Poncelet's porism starts instead from the existence of one bicentric
quadrilateral and permits any prescribed point of the outer circle as a vertex.

## References

* W. E. Byerly, [*The In- and-Circumscribed Quadrilateral*](https://doi.org/10.2307/1967103),
  Annals of Mathematics 10 (1909), 123–128, Case I and equation (VI), pp. 124–126.
* R. A. Johnson, *Modern Geometry*, Houghton Mifflin (1929), §124, Corollary, p. 95.
-/

open scoped Affine

@[expose] public section

namespace EuclideanGeometry.Sphere

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **Converse of Fuss's theorem.** Let two circles of positive radii $r$ and $R$ in a Euclidean
plane have centers at distance $x$, with $x+r<R$. If $(R^2-x^2)^2=2r^2(R^2+x^2)$, there are four
distinct vertices on the outer circle with strictly crossing diagonals and with the inner circle
as an incircle. The tangency points lie on the closed sides.

Source: Byerly (1909), pp. 124–126, Case I; the polynomial identity is equation (VI) with
positive denominators cleared. -/
theorem_wanted exists_bicentric_quadrilateral_of_fuss_radius_identity
    [Fact (Module.finrank ℝ V = 2)] {outer inner : Sphere P}
    (hr : 0 < inner.radius)
    (hNested : dist inner.center outer.center + inner.radius < outer.radius)
    (hFuss :
      let x := dist inner.center outer.center
      (outer.radius ^ 2 - x ^ 2) ^ 2 =
        2 * inner.radius ^ 2 * (outer.radius ^ 2 + x ^ 2)) :
    ∃ a b c d p : P, Function.Injective ![a, b, c, d] ∧
      a ∈ outer ∧ b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧
      Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧ inner.IsQuadrilateralIncircle a b c d

/-- **Poncelet's porism for bicentric quadrilaterals.** Suppose one convex bicentric
quadrilateral exists for two strictly nested circles. Every point $a$ on the outer circle
can be the first vertex of a convex bicentric quadrilateral for the same pair of circles.
The four vertices are distinct, their diagonals cross strictly, and all tangencies to the
inner circle occur on the closed sides.

Source: Johnson (1929), §124, Corollary, p. 95. -/
theorem_wanted exists_bicentric_quadrilateral_through_of_exists
    [Fact (Module.finrank ℝ V = 2)] {outer inner : Sphere P}
    (hNested : dist inner.center outer.center + inner.radius < outer.radius)
    (hExists : ∃ a b c d p : P, Function.Injective ![a, b, c, d] ∧
      a ∈ outer ∧ b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧
      Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧ inner.IsQuadrilateralIncircle a b c d)
    {a : P} (ha : a ∈ outer) :
    ∃ b c d p : P, Function.Injective ![a, b, c, d] ∧
      b ∈ outer ∧ c ∈ outer ∧ d ∈ outer ∧
      Sbtw ℝ a p c ∧ Sbtw ℝ b p d ∧ inner.IsQuadrilateralIncircle a b c d

end EuclideanGeometry.Sphere
