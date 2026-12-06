/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.Complex.Trigonometric

public section

namespace EuclideanGeometry

/-- **Brocard points and Brocard angle.** An affinely independent triangle in a
two-dimensional real Euclidean affine space has unique interior first and second Brocard
points, for the vertex orderings `A, B, C` and `A, C, B`. Interior membership means strictly
positive barycentric weights summing to one. The angles are unoriented, so either orientation
is allowed. Both points have the same Brocard angle, whose cotangent is the sum of the
cotangents of the three vertex angles. In an equilateral triangle, both points are the center,
represented by the centroid, and the angle is `π / 6`.

Sources: R. A. Johnson, *Modern Geometry*, Houghton Mifflin, 1929, §§433–434, pp. 264–266,
<https://archive.org/details/bwb_P9-AFM-481>; K. S. Kedlaya, *Geometry Unbound*, version of
17 January 2006, §7.6, Fact 7.6.1, p. 61,
<https://kskedlaya.org/geometryunbound/gu-060118.pdf>; Wikipedia, *Brocard points*,
revision 1320682382,
<https://en.wikipedia.org/w/index.php?title=Brocard_points&oldid=1320682382>. -/
theorem_wanted exists_unique_brocard_points
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let inside : P → Prop := fun X ↦ ∃ x y z : ℝ,
      0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧
        X -ᵥ A = y • (B -ᵥ A) + z • (C -ᵥ A)
    ∃ K L : P,
      (inside K ∧ ∠ K A B = ∠ K B C ∧ ∠ K B C = ∠ K C A ∧
        ∀ X : P, inside X → ∠ X A B = ∠ X B C → ∠ X B C = ∠ X C A → X = K) ∧
      (inside L ∧ ∠ L A C = ∠ L C B ∧ ∠ L C B = ∠ L B A ∧
        ∀ X : P, inside X → ∠ X A C = ∠ X C B → ∠ X C B = ∠ X B A → X = L) ∧
      ∠ L A C = ∠ K A B ∧
      Real.cot (∠ K A B) =
        Real.cot (∠ C A B) + Real.cot (∠ A B C) + Real.cot (∠ B C A) ∧
      (dist C B = dist A C → dist A C = dist B A →
        K = L ∧ K = ((1 / 3 : ℝ) • (B -ᵥ A) + (1 / 3 : ℝ) • (C -ᵥ A)) +ᵥ A ∧
        ∠ K A B = Real.pi / 6)

end EuclideanGeometry
