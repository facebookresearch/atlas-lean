/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.Incenter.Basic

@[expose] public section

namespace MathlibExt.Geometry.IncircleTouchChordWanted

open AffineSubspace EuclideanGeometry
open scoped Affine

/-- In a nondegenerate triangle `ABC` in a two-dimensional real Euclidean affine space,
let `I` be the incenter, and let the incircle touch `BC`, `CA`, `AB` at `D`, `E`, `F`.
Then `C ≠ I`, `E ≠ F`, and `B ≠ I`. The full lines `CI` and `EF` have a unique common
point `T`, the orthogonal projection of `B` onto `CI`. It is distinct from `B` and `C`,
and `∠ B T C = π / 2`. The points `T`, `I`, `D`, `B`, `F` lie on the sphere with
diameter `BI`, and `T` lies on the line through the midpoints of `AB` and `BC`.

The vertices `A`, `B`, `C` are `t.points 0`, `t.points 1`, `t.points 2`; the touchpoints
`D`, `E`, `F` are `t.touchpoint ∅ 0`, `t.touchpoint ∅ 1`, `t.touchpoint ∅ 2`.
Source: Yufei Zhao, *Lemmas in Euclidean Geometry* (2007), Lemma 8,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
theorem_wanted touch_chord_right_angle {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (t : Affine.Triangle ℝ P) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let I := t.incenter
    let D := t.touchpoint ∅ 0
    let E := t.touchpoint ∅ 1
    let F := t.touchpoint ∅ 2
    let L := line[ℝ, C, I]
    let R := line[ℝ, E, F]
    letI : Nonempty L := ⟨⟨C, left_mem_affineSpan_pair ℝ C I⟩⟩
    ∃ T : P, T ∈ L ∧ T ∈ R ∧ (∀ X : P, X ∈ L → X ∈ R → X = T) ∧
      T = (orthogonalProjection L B : P) ∧ T ≠ B ∧ T ≠ C ∧ C ≠ I ∧ E ≠ F ∧ B ≠ I ∧
      ∠ B T C = Real.pi / 2 ∧ ({T, I, D, B, F} : Set P) ⊆ (Sphere.ofDiameter B I : Set P) ∧
      T ∈ line[ℝ, midpoint ℝ A B, midpoint ℝ B C]

end MathlibExt.Geometry.IncircleTouchChordWanted
